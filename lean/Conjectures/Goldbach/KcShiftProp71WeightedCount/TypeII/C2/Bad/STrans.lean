import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.Trans
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SBase

/-! MinBadShift, part STrans: from the admissible family of the Defs (marks `KcShiftTII.markSet x N`,
indexed by `Fin k`) to the abstract marks `MHs` of SBase (indexed by `Finset.range k`, with the
mark range `Bd = ⌊5x⌋ + |N|`).  Forked from KcTargetThm26BilinearV2/Minor/Bad/Trans.lean and
Minor/Red/Marks.lean (origin/main); the extension `LamExt` and the index lemmas are reused.
At a fixed shift the condition `p ∤ N` holds for every mark, since the marks exceed `|N|`. -/

namespace KcThm26.BadB.Sh


lemma LamExt_ge_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k) (j : ℕ) :
    lam 1 ≤ KcThm26.BadB.LamExt k lam j := by
  unfold KcThm26.BadB.LamExt
  have h1 : lam 1 ≤ lam (min (j + 1) k) :=
    KcShiftTII.HA.lam_one_le hF hB hL _ (le_min (by omega) hk) (min_le_right _ _)
  have h0 : 0 ≤ lam (min (j + 1) k) := (KcShiftTII.HA.lam_one_pos hF hB hL).le.trans h1
  have h7 : (1 : ℝ) ≤ 7 ^ (j + 1 - k) := one_le_pow₀ (by norm_num)
  nlinarith

lemma LamExt_step_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (j : ℕ) : 7 * KcThm26.BadB.LamExt k lam j ≤ KcThm26.BadB.LamExt k lam (j + 1) := by
  unfold KcThm26.BadB.LamExt
  rcases Nat.lt_or_ge (j + 1) k with h | h
  · rw [min_eq_left h.le, min_eq_left h, show j + 1 - k = 0 by omega,
      show j + 1 + 1 - k = 0 by omega]
    simpa using hF.2.2 (j + 1) (by omega) h
  · rw [min_eq_right h, min_eq_right (by omega), show j + 1 + 1 - k = (j + 1 - k) + 1 by omega,
      pow_succ]
    exact le_of_eq (by ring)

lemma LamExt_sum_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j ≤ 7 / 3 * lam k := by
  have h0 : ∀ j, 0 ≤ KcThm26.BadB.LamExt k lam j := fun j =>
    (KcShiftTII.HA.lam_one_pos hF hB hL).le.trans (LamExt_ge_s hF hB hL hk j)
  have h6 : ∀ m, 6 * ∑ j ∈ Finset.range m, KcThm26.BadB.LamExt k lam j ≤
      KcThm26.BadB.LamExt k lam m := by
    intro m
    induction m with
    | zero => simpa using h0 0
    | succ n ih => rw [Finset.sum_range_succ]; linarith [LamExt_step_s hF n]
  have hsum : ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j =
      2 * ∑ j ∈ Finset.range k, KcThm26.BadB.LamExt k lam j := by rw [Finset.mul_sum]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e := KcThm26.BadB.LamExt_lt (k := k) (lam := lam) (j := m) (by omega)
  have h6m := h6 m
  rw [hsum, hm, Finset.sum_range_succ, ← hm, e]
  rw [e] at h6m
  rw [show m + 1 = k by omega] at *
  linarith

lemma exp_twenty_ge' : (1296 : ℝ) ≤ Real.exp 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by
    have := Real.add_one_le_exp (5 : ℝ); linarith
  have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (1296 : ℝ) = 6 ^ 4 := by norm_num
    _ ≤ Real.exp 5 ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4

/-- For `log x ≥ e^20` an admissible family satisfies the size hypotheses of `MHs`. -/
lemma family_large_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 2 ≤ B₀) (hθ2 : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log x) :
    40 ≤ lam 1 ∧ 2 * lam k ≤ Real.log x ∧
      2 * Real.log x * Real.exp (-(lam 1)) ≤ 1 / 120 := by
  set L := Real.log x with hLdef
  have h1296 := exp_twenty_ge'
  have hLpos : 0 < L := by linarith
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hlam1 : B₀ * Real.log L ≤ lam 1 := hF.1
  have h2log : 2 * Real.log L ≤ lam 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hk : lam k ≤ L ^ θ₂ := hF.2.1
    have hL1 : 1 ≤ L := by linarith
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
    rw [← Real.sqrt_eq_rpow] at hrp
    have hsq := Real.sq_sqrt hLpos.le
    have hs2 : 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  · have hexp : Real.exp (-(lam 1)) ≤ Real.exp (-(2 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(2 * Real.log L)) = 1 / (L * L) := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log (L * L) by
        rw [Real.log_mul hLpos.ne' hLpos.ne']; ring, Real.exp_log (by positivity), one_div]
    rw [hval] at hexp
    calc 2 * L * Real.exp (-(lam 1)) ≤ 2 * L * (1 / (L * L)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith

lemma MHs_of_family {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 2 ≤ B₀) (hθ : θ₂ < 1 / 2) (hk : 1 ≤ k)
    (hL : Real.exp 20 ≤ Real.log x)
    (hKL : 7 / 3 * Real.log x ^ θ₂ ≤ Real.log x) :
    MHs x k (KcThm26.BadB.LamExt k lam) (Finset.range k) (lam 1)
        (∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j) ∧
      ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j ≤ 7 / 3 * Real.log x ^ θ₂ := by
  obtain ⟨h40, -, hsub⟩ := family_large_s hF hB hθ hL
  have hB0 : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := by
    have := exp_twenty_ge'; linarith
  have hK : ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j ≤
      7 / 3 * Real.log x ^ θ₂ := by
    have := LamExt_sum_s hF hB0 hL1 hk
    have hk' : lam k ≤ Real.log x ^ θ₂ := hF.2.1
    linarith
  refine ⟨⟨Finset.card_range k, h40, LamExt_ge_s hF hB0 hL1 hk, LamExt_step_s hF, le_rfl,
    hK.trans hKL, hsub⟩, hK⟩

/-- The marks in the two descriptions: below `x` and above `|N|`. -/
lemma inInt_iff_mark_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {j : ℕ} (hj : j < k)
    (h2 : 2 * lam (j + 1) ≤ Real.log x) (hx : 0 < x) (hN : N ≠ 0)
    (hNl : (N.natAbs : ℝ) < Real.exp (lam (j + 1))) (p : ℕ) :
    (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
      p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩ := by
  rw [KcShiftTII.HA.mem_markSet, KcThm26.BadB.LamExt_lt hj]
  constructor
  · rintro ⟨hp, -, h1, h2'⟩
    refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2'⟩
    have : (p : ℝ) ≤ 5 * x := by
      calc (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) := h2'
        _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 h2
        _ = x := Real.exp_log hx
        _ ≤ 5 * x := by linarith
    have hfl : p ≤ Nat.floor (5 * x) := Nat.le_floor this
    omega
  · rintro ⟨-, hp, h1, h2'⟩
    refine ⟨hp, ?_, h1, h2'⟩
    intro hdvd
    have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
    have hle : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd
    have hler : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hle
    linarith

/-- Products of one mark per index of `U`, in the two indexings. -/
lemma prodOn_iff_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (inI : ℕ → ℕ → Prop)
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ), inI j p ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩)
    (U : Finset (Fin k)) (n : ℕ) :
    (∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ KcShiftTII.markSet x N k lam i) ∧ n = ∏ i ∈ U, f i) ↔
      (∃ g : ℕ → ℕ, (∀ j ∈ U.map Fin.valEmbedding, inI j (g j)) ∧
        n = ∏ j ∈ U.map Fin.valEmbedding, g j) := by
  classical
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      have := (hP i.val i.isLt (f i)).2 (hf i hi)
      simpa [Fin.valEmbedding, i.isLt] using this
    · rw [hn, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Fin.valEmbedding, i.isLt]
  · rintro ⟨g, hg, hn⟩
    refine ⟨fun i => g i.val, ?_, ?_⟩
    · intro i hi
      exact (hP i.val i.isLt (g i.val)).1 (hg _ (Finset.mem_map_of_mem _ hi))
    · rw [hn, Finset.prod_map]
      rfl

/-- Products of `m` distinct marks per index, in the two indexings. -/
lemma prodCard_iff_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (P_j : ℕ → Finset ℕ)
    (hP : ∀ (j : ℕ) (hj : j < k), P_j j = KcShiftTII.markSet x N k lam ⟨j, hj⟩) (m c : ℕ) :
    (∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (KcShiftTII.markSet x N k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p) ↔
      (∃ S : ℕ → Finset ℕ, (∀ j ∈ Finset.range k, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Finset.range k, ∏ p ∈ S j, p) := by
  classical
  constructor
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [hj', dite_true]
      rw [hP j hj']
      exact hS _
    · rw [hc, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [i.isLt]
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun i => S i.val, ?_, ?_⟩
    · intro i
      have := hS i.val (Finset.mem_range.2 i.isLt)
      rwa [hP i.val i.isLt] at this
    · rw [hc, ← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p) k]

open Classical in
/-- The good-state condition in the two indexings. -/
lemma good_iff_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩)
    (A_Y : Finset ℕ) (Y D c : ℕ) (r : ℝ) :
    let P := KcShiftTII.markSet x N k lam
    let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
      ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)
    let P_j := fun j : ℕ => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let isProdOn' := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    ((∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := lam ((i_star : ℕ) + 1)
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn (Finset.univ \ I))
        let V_out := ∏ i ∈ Finset.univ \ I, V_i i
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4)) ↔
      (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := KcThm26.BadB.LamExt k lam i_star
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (Finset.range k \ I))
        let V_out := ∏ j ∈ Finset.range k \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))) := by
  intro P V_i distInt isProdOn inInt P_j V_j isProdOn'
  have hPeq : ∀ (j : ℕ) (hj : j < k), P_j j = P ⟨j, hj⟩ := by
    intro j hj
    ext p
    constructor
    · intro hp
      exact (hP j hj p).1 (Finset.mem_filter.1 hp).2
    · intro hp
      have h2 := (hP j hj p).2 hp
      have h3 := (KcShiftTII.HA.mem_markSet.1 hp).1
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h3, h2⟩
  have hprod : ∀ (U : Finset (Fin k)) (n : ℕ),
      isProdOn U n ↔ isProdOn' (U.map Fin.valEmbedding) n := fun U n => prodOn_iff_s inInt hP U n
  have hone : ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
      let i_star := I.max' hI
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOn (I.erase i_star)) =
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn' ((I.map Fin.valEmbedding).erase (i_star : ℕ))) ∧
        (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOn (Finset.univ \ I)) =
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn' (Finset.range k \ I.map Fin.valEmbedding)) ∧
        ∏ i ∈ Finset.univ \ I, V_i i = ∏ j ∈ Finset.range k \ I.map Fin.valEmbedding, V_j j ∧
        lam ((i_star : ℕ) + 1) = KcThm26.BadB.LamExt k lam (i_star : ℕ) := by
    intro I hI i_star
    refine ⟨?_, ?_, ?_, (KcThm26.BadB.LamExt_lt i_star.isLt).symm⟩
    · apply Finset.filter_congr
      intro n _
      rw [hprod, KcThm26.BadB.map_erase_val]
    · apply Finset.filter_congr
      intro n _
      rw [hprod, KcThm26.BadB.map_sdiff_val]
    · rw [← KcThm26.BadB.map_sdiff_val, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      show V_i i = V_j (i : ℕ)
      simp only [V_i, V_j]
      rw [hPeq i.val i.isLt]
  constructor
  · intro h I' hI' hne
    obtain ⟨I, rfl⟩ := KcThm26.BadB.exists_map_val (k := k) I' (Finset.mem_powerset.1 hI')
    have hIne : I.Nonempty := Finset.map_nonempty.1 hne
    have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hIne : Fin k) : ℕ) :=
      KcThm26.BadB.max'_map_val I hIne
    obtain ⟨hZ, hT, hV, hl⟩ := hone I hIne
    have h1 := h I hIne
    simp only [] at h1 ⊢
    rw [hmax]
    rw [hZ, hT, hV, hl] at h1
    exact h1
  · intro h I hI
    have hne : (I.map Fin.valEmbedding).Nonempty := Finset.map_nonempty.2 hI
    have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hI : Fin k) : ℕ) :=
      KcThm26.BadB.max'_map_val I hI
    obtain ⟨hZ, hT, hV, hl⟩ := hone I hI
    have h1 := h (I.map Fin.valEmbedding) (Finset.mem_powerset.2 (by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
      exact Finset.mem_range.2 i.isLt)) hne
    simp only [] at h1 ⊢
    rw [hmax] at h1
    rw [hZ, hT, hV, hl]
    exact h1

lemma inA_iff_prod_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j))
    (a : ℕ) :
    KcShiftTII.InA x N k lam a ↔ ∃ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftTII.markSet x N k lam i) ∧ a = ∏ i, f i := by
  classical
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftTII.markSet x N k lam i) → Function.Injective f := by
    intro f hf i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := hf i
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hf j)
  constructor
  · intro hA
    exact KcShiftTII.HA.inA_prod hdisj hA
  · rintro ⟨f, hf, rfl⟩
    have hinj := hinj_of f hf
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin k)), (f i).Prime :=
      fun i _ => (KcShiftTII.HA.mem_markSet.mp (hf i)).2.1
    obtain ⟨hsq, hpf⟩ := KcThm26.BadB.squarefree_prod_distinct_primes Finset.univ f hprime
      (hinj.injOn)
    refine ⟨hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      rw [Finset.card_eq_one]
      refine ⟨f i, ?_⟩
      ext y
      rw [hpf, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hj⟩
        by_contra hne
        have hji : j ≠ i := fun h => hne (h ▸ rfl)
        exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hj
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hf i⟩

lemma inA_iff_old_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j))
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩)
    (a : ℕ) :
    KcShiftTII.InA x N k lam a ↔ ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
        a = ∏ j ∈ Finset.range k, f j := by
  rw [inA_iff_prod_s hdisj a, ← KcThm26.BadB.map_univ_range]
  rw [← prodOn_iff_s (fun j p => p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) hP Finset.univ a]
  simp only [Finset.mem_univ, true_implies]

lemma Vmass_eq_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩) :
    KcShiftTII.Vmass x N k lam = ∏ j ∈ Finset.range k,
      ∑ p ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)), (1 : ℝ) / (p : ℝ) := by
  classical
  unfold KcShiftTII.Vmass
  rw [← Fin.prod_univ_eq_prod_range (fun j =>
    ∑ p ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)), (1 : ℝ) / (p : ℝ)) k]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨(KcShiftTII.HA.mem_markSet.1 hp).1, (hP i.val i.isLt p).2 hp⟩
  · intro hp
    rw [Finset.mem_filter] at hp
    exact (hP i.val i.isLt p).1 hp.2

end KcThm26.BadB.Sh
