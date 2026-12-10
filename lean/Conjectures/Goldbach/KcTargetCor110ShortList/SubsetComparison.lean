import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetMinor
import Conjectures.Goldbach.KcTargetThm119FewMultiples.Comparison
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIIRanges

namespace GoldbachCor110

open Classical Finset Filter Complex ArithmeticFunction KcThm26
open GoldbachPreparation GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.TypeIBrun GoldbachPreparation.VaughanClosure
open GoldbachPreparation.TypeIIBoxes GoldbachFewMultiples
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalMuPhiRough

noncomputable section

def family7 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => InA N 7 (markLam N) a)

def badSet (N : ℕ) : Finset ℕ :=
  (family7 N).filter (fun a => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + a * q)

def etaE (E : Finset ℕ) (Y : ℕ) (t : ℝ) : ℝ :=
  if ∃ a ∈ E, (a : ℝ) / (Y : ℝ) = t then bump0 t else 0

lemma etaE_01 (E : Finset ℕ) (Y : ℕ) (t : ℝ) : 0 ≤ etaE E Y t ∧ etaE E Y t ≤ 1 := by
  by_cases h : ∃ a ∈ E, (a : ℝ) / (Y : ℝ) = t
  · rw [etaE, ite_eq_left h]
    exact isBump_bump0.2.2 t
  · rw [etaE, ite_eq_right h]
    norm_num

lemma etaE_eval (E : Finset ℕ) {Y : ℕ} (hY : 1 ≤ Y) (a : ℕ) :
    etaE E Y ((a : ℝ) / (Y : ℝ)) = if a ∈ E then bump0 ((a : ℝ) / (Y : ℝ)) else 0 := by
  have hY0 : (Y : ℝ) ≠ 0 := by positivity
  by_cases ha : a ∈ E
  · have hex : ∃ b ∈ E, (b : ℝ) / (Y : ℝ) = (a : ℝ) / (Y : ℝ) := ⟨a, ha, rfl⟩
    rw [etaE, ite_eq_left hex, ite_eq_left ha]
  · have hnex : ¬ ∃ b ∈ E, (b : ℝ) / (Y : ℝ) = (a : ℝ) / (Y : ℝ) := by
      rintro ⟨b, hb, hab⟩
      have hba : b = a := Nat.cast_inj.mp ((div_left_inj₀ hY0).mp hab)
      exact ha (hba ▸ hb)
    rw [etaE, ite_eq_right hnex, ite_eq_right ha]

def divisorMarksE (E : Finset ℕ) (u : ℕ) : Finset ℕ :=
  E.filter (fun a => a ∣ u)

def bilinearSumE (N : ℕ) (E I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * ∑ a ∈ divisorMarksE E (N - m * n), c ((N - m * n) / a)

def boxTermE (N : ℕ) (E : Finset ℕ) (a b u v : ℕ) (g c : ℕ → ℂ) (m n : ℕ) : ℂ :=
  clipped N a b muC m * clipped N u v g n * ∑ A ∈ divisorMarksE E (N - m * n), c ((N - m * n) / A)

def centerBoxTermE (N : ℕ) (E : Finset ℕ) (a b u v : ℕ) (g c : ℕ → ℂ) (d r : ℕ) : ℂ :=
  if N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N then boxTermE N E a b u v g c d r else 0

private lemma inner_eq_E (N J u : ℕ) (E : Finset ℕ) (hE : E ⊆ family7 N)
    (hu1 : 1 ≤ u) (huN : u ≤ N) (c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N 7 (markLam N) a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ a ∈ divisorMarksE E u, c (u / a) =
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N 7 (markLam N) (2 ^ j),
        (if u = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) := by
  have hmemE : ∀ a ∈ E, (1 ≤ a ∧ a ≤ N) ∧ InA N 7 (markLam N) a := by
    intro a ha
    have hf := Finset.mem_filter.mp (hE ha)
    exact ⟨Finset.mem_Icc.mp hf.1, hf.2⟩
  have h1 : ∀ j ∈ Finset.range J,
      ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N 7 (markLam N) (2 ^ j),
        (if u = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ E, (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) := by
    intro j _
    rw [Finset.sum_comm]
    have hq_sum : ∀ a ∈ AY N 7 (markLam N) (2 ^ j),
        ∑ q ∈ Finset.Icc 1 N,
          (if u = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        if a ∈ E then
          (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)
        else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Nat.one_le_pow j 2 (by decide)).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      rw [etaE_eval E (Nat.one_le_pow j 2 (by decide)) a]
      by_cases haE : a ∈ E
      · simp only [haE, ite_true]
        by_cases hdvd : a ∣ u
        · simp only [hdvd, ite_true]
          have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) ha1
          have hqN : u / a ≤ N := (Nat.div_le_self u a).trans huN
          rw [Finset.sum_eq_single (u / a)]
          · rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm]
          · intro q _ hqne
            refine ite_eq_right fun heq => hqne ?_
            have := congrArg (· / a) heq
            simpa [Nat.mul_div_cancel_left q ha1] using this.symm
          · intro hmiss
            exact False.elim (hmiss (Finset.mem_Icc.mpr ⟨hq1, hqN⟩))
        · simp only [hdvd, ite_false]
          exact Finset.sum_eq_zero fun q _ => ite_eq_right fun heq => hdvd ⟨q, heq⟩
      · simp only [haE, ite_false, Complex.ofReal_zero, mul_zero, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hq_sum, ← Finset.sum_filter]
    let AYj := AY N 7 (markLam N) (2 ^ j)
    have hleft : ∑ a ∈ AYj.filter (fun a => a ∈ E),
        (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ AYj ∩ E,
        (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, Finset.mem_inter]
    rw [hleft]
    apply Finset.sum_subset Finset.inter_subset_right
    intro a haE hnot
    have haAY : a ∉ AYj := fun h => hnot (Finset.mem_inter.mpr ⟨h, haE⟩)
    have hm := hmemE a haE
    have haInA : InA N 7 (markLam N) a := hm.2
    have hnotIcc : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := by
      intro h; exact haAY (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, haInA⟩)
    have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hb : bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
      apply isBump_bump0.2.1
      rcases not_and_or.mp hnotIcc with h | h
      · left; rw [div_le_one hY]; exact_mod_cast (Nat.lt_of_not_le h).le
      · right; rw [le_div_iff₀ hY]; exact_mod_cast (Nat.lt_of_not_le h).le
    simp only [hb, Complex.ofReal_zero, mul_zero, ite_self]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ a ∈ E, ∑ j ∈ Finset.range J,
      (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      if a ∣ u then c (u / a) else 0 := by
    intro a ha
    by_cases hdvd : a ∣ u
    · simp only [ite_eq_left hdvd, ← Finset.mul_sum]
      have hm := hmemE a ha
      have hb := hA a hm.1.1 hm.1.2 hm.2
      have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
      have : ∑ j ∈ Finset.range J, ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
      rw [this, mul_one]
    · simp [hdvd]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  rfl

theorem decomp_E (N J : ℕ) (E I₁ I₂ : Finset ℕ) (hE : E ⊆ family7 N)
    (α β c : ℕ → ℂ)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N 7 (markLam N) a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    bilinearSumE N E I₁ I₂ α β c =
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SY N 7 (markLam N) (etaE E (2 ^ j)) I₁ I₂ α β (2 ^ j) q := by
  unfold bilinearSumE
  set F := fun (j q a m n : ℕ) =>
    (if N - m * n = a * q then
      c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) * (α m * β n) with hF
  have e1 : ∀ j q, c q * SY N 7 (markLam N) (etaE E (2 ^ j)) I₁ I₂ α β (2 ^ j) q =
      ∑ a ∈ AY N 7 (markLam N) (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [SY, Finset.mul_sum, Finset.sum_filter, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  simp only [e1]
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N 7 (markLam N) (2 ^ j),
        ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N 7 (markLam N) (2 ^ j),
        F j q a m n := by
    intro j
    have hsw : ∀ q, ∑ a ∈ AY N 7 (markLam N) (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AY N 7 (markLam N) (2 ^ j), F j q a m n := by
      intro q
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    simp only [hsw]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  simp only [e2]
  rw [Finset.sum_comm (s := Finset.range J)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_comm (s := Finset.range J)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hlt := hmn m hm n hn
  have hin := inner_eq_E N J (N - m * n) E hE (by omega) (Nat.sub_le _ _) c hA
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N 7 (markLam N) (2 ^ j),
        F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N 7 (markLam N) (2 ^ j),
        (if N - m * n = a * q then
          c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
        (α m * β n) := by
    simp only [Finset.sum_mul, hF]
  rw [e3, ← hin]
  ring

theorem scale_sum_E {N J : ℕ} {E I₁ I₂ : Finset ℕ} (hE : E ⊆ family7 N)
    {α β c : ℕ → ℂ} {K E_exp : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hc : ∀ q, ‖c q‖ ≤ vonMangoldt q)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N 7 (markLam N) a → 2 ≤ a ∧ a ≤ 2 ^ J)
    (hQ : ∀ j ∈ Finset.range J, (AY N 7 (markLam N) (2 ^ j)).Nonempty →
      QY N 7 (markLam N) (etaE E (2 ^ j)) I₁ I₂ α β (2 ^ j) ≤
        K * N * (2 ^ j : ℕ) * (Real.log (N : ℝ)) ^ (-E_exp)) :
    ‖bilinearSumE N E I₁ I₂ α β c‖ ≤
      (J : ℝ) * (Real.sqrt ((Real.log 4 + 4) * K) * N * (Real.log (N : ℝ)) ^ ((1 - E_exp) / 2)) := by
  let L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let K' := (Real.log 4 + 4) * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  rw [decomp_E N J E I₁ I₂ hE α β c hmn hA]
  apply (norm_sum_le ..).trans
  have hs : ∀ j ∈ Finset.range J,
      ‖∑ q ∈ Finset.Icc 1 N, c q * SY N 7 (markLam N) (etaE E (2 ^ j)) I₁ I₂ α β (2 ^ j) q‖ ≤
        Real.sqrt K' * N * L ^ ((1 - E_exp) / 2) := by
    intro j hj
    have hr : 0 ≤ Real.sqrt K' * N * L ^ ((1 - E_exp) / 2) := by positivity
    by_cases hne : (AY N 7 (markLam N) (2 ^ j)).Nonempty
    swap
    · simpa only [fun q => SY_empty N 7 (markLam N) (etaE E (2 ^ j)) I₁ I₂ α β _ q hne,
        mul_zero, sum_const_zero, norm_zero] using hr
    have hy : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hcs := cauchy_scale_mangoldt N 7 (markLam N) (etaE E (2 ^ j)) I₁ I₂ α β c hc (2 ^ j) hy
    have hform := hQ j hj hne
    have hp : (L ^ ((1 - E_exp) / 2)) ^ 2 = L * L ^ (-E_exp) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le,
        show ((1 - E_exp) / 2) * (2 : ℕ) = 1 + (-E_exp) by push_cast; ring,
        Real.rpow_add hL, Real.rpow_one]
    have hbd : _ ≤ (Real.sqrt K' * N * L ^ ((1 - E_exp) / 2)) ^ 2 := calc
      _ ≤ ((Real.log 4 + 4) * L * ((N : ℝ) / (2 ^ j : ℕ))) * (K * N * (2 ^ j : ℕ) * L ^ (-E_exp)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hK', hp]; dsimp [K']; field_simp
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _j ∈ Finset.range J, Real.sqrt K' * N * L ^ ((1 - E_exp) / 2) := Finset.sum_le_sum hs
       _ = _ := by simp [K', L]

theorem mode_identity_E {N M a b u v : ℕ} (E : Finset ℕ) (hL : 0 < Real.log (N : ℝ))
    (g c : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTermE N E a b u v g c m n * (phase t m * phase t n) =
    (((Real.log (N : ℝ)) ^ (99 / 100 : ℝ) : ℝ) : ℂ) *
      bilinearSumE N E (Ioc a b) (Ioc u v)
        (GoldbachPowers113.roughMobiusCoeff N M a b (sharpCut N) 0 t) (normalizedBeta N u v t g) c := by
  let w := (Real.log (N : ℝ)) ^ (99 / 100 : ℝ)
  have hw : (w : ℂ) * (((Real.log (N : ℝ)) ^ (-(99 / 100) : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hL]; norm_num
  unfold bilinearSumE
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [rough_alpha]
  unfold boxTermE normalizedBeta
  change _ = (w : ℂ) * _
  linear_combination -(clipped N a b muC m * clipped N u v g n *
    (∑ A ∈ divisorMarksE E (N - m * n), c ((N - m * n) / A)) * (phase t m * phase t n)) * hw

theorem uniform_modes_E {G : ℝ} (hG : 0 < G) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1 ≤ A → A ≤ N → InA N 7 (markLam N) A → 2 ≤ A ∧ A ≤ 2 ^ markScales N) →
    ∀ E : Finset ℕ, E ⊆ family7 N →
    ∀ a b u v : ℕ, Ranges N (3 / 100) (1 / 32) a u a b u v →
    ∀ g c : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    (∀ q, ‖c q‖ ≤ vonMangoldt q) →
    ∀ t : ℝ, |t| ≤ (Real.log N) ^ G →
      ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTermE N E a b u v g c m n * (phase t m * phase t n)‖ ≤
        K * N * (Real.log (N : ℝ)) ^ (-(11 / 10 : ℝ)) := by
  obtain ⟨K, hK, he⟩ := seven_blocks_unif (δ := 3 / 100) (ηc := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let κ := Real.sqrt ((Real.log 4 + 4) * K)
  have hk : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hk, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hA1 : 0 < sevenTwist := by norm_num [sevenTwist, majorTwist]
  have hs := small_twists_full (δ := 3 / 100) (A₀ := 869 / 200) (A₁ := sevenTwist) (G₀ := G) (ζ := 99 / 100)
      (by norm_num) (by norm_num) (by norm_num) hA1 hG (by norm_num) (by norm_num)
  filter_upwards [he, hs, marked_prime_twists, family_seven, mark_scales_upper (by norm_num : (0 : ℝ) < 1 / 100),
      hl.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)] with N hb hS hP hFam hJ hL hN
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  intro hA E hE a b u v hr g c hg hc t ht
  obtain ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩ := hr
  have hu1 : (1 : ℝ) ≤ u := (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (0 : ℝ) ≤ 3 / 100)).trans hud
  have haN : a ≤ N := by
    exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] : (a : ℝ) ≤ a * u).trans hmax)
  let α := GoldbachPowers113.roughMobiusCoeff N a a b (sharpCut N) 0 t
  let β := normalizedBeta N u v t g
  have hco := mode_coeffs (M := a) (a := a) (b := b) hL g hg t
  have hcm := hS a a b had haN haa hb' t 0 ht le_rfl zero_le_one
  have hP' : HypP N (869 / 200) sevenTwist (markLam N 1) := by simpa [markLam] using hP
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m * n < N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans_lt (by nlinarith only [hN'] : (1 - (1 / 32 : ℝ)) * N < N))
  have hh := scale_sum_E (N := N) (J := markScales N) hE
      (α := α) (β := β) (E_exp := 26 / 5) hN hK.le hc hmn hA (by
    intro j _ hAY
    have hqj := hb (etaE E (2 ^ j)) (etaE_01 E (2 ^ j)) _ hFam a u a b u v
      ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩ α β hco.1 hco.2 hcm hP'
      (2 ^ j) (Nat.one_le_pow _ _ (by decide)) hAY
    exact hqj.trans (by gcongr))
  rw [mode_identity_E (M := a) E hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _)).trans
  change L ^ (99 / 100 : ℝ) * ((markScales N : ℝ) * (κ * N * L ^ ((1 - 26 / 5) / 2 : ℝ))) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity)) (Real.rpow_nonneg hp.le _)).trans
  change L ^ (99 / 100 : ℝ) * (L ^ (1 / 100 : ℝ) * (κ * N * L ^ ((1 - 26 / 5) / 2 : ℝ))) ≤ κ * N * L ^ (-(11 / 10 : ℝ))
  have heq : L ^ (99 / 100 : ℝ) * L ^ (1 / 100 : ℝ) * L ^ ((1 - 26 / 5) / 2 : ℝ) = L ^ (-(11 / 10 : ℝ)) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  exact le_of_eq (by linear_combination κ * N * heq)

theorem term_sup_E {N a b u v : ℕ} (E : Finset ℕ) (hE : E ⊆ family7 N) (hL : 0 < Real.log (N : ℝ))
    (hA : ∀ A, 1 ≤ A → A ≤ N → InA N 7 (markLam N) A → (A : ℝ) ≤ (Real.log N) ^ (6300000000 : ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) {m n : ℕ} (hn : n ∈ Ioc u v) :
    ‖boxTermE N E a b u v g primeLog m n‖ ≤ (Real.log (N : ℝ)) ^ (6300000002 : ℝ) := by
  let L := Real.log (N : ℝ)
  have hm' : ‖clipped N a b muC m‖ ≤ 1 := by
    by_cases hh : supported N a b m
    · simpa only [clipped, ite_eq_left hh] using muC_norm m
    · simp [clipped, hh]
  have hn' : ‖clipped N u v g n‖ ≤ L := by
    by_cases hh : supported N u v n
    · simpa only [clipped, ite_eq_left hh] using hg n hn
    · simp [clipped, hh, L, Real.log_natCast_nonneg]
  let S := divisorMarksE E (N - m * n)
  have hq (A : ℕ) : ‖primeLog ((N - m * n) / A)‖ ≤ L := by
    let q := (N - m * n) / A
    have hqN : q ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
    by_cases hp : q.Prime
    · change ‖primeLog q‖ ≤ _
      rw [primeLog, ite_eq_left hp, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg q)]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hqN)
    · change ‖primeLog q‖ ≤ _
      rw [primeLog, ite_eq_right hp, norm_zero]; exact hL.le
  have hs := (norm_sum_le S (fun A => primeLog ((N - m * n) / A))).trans
    (Finset.sum_le_sum fun A (_ : A ∈ S) => hq A)
  simp only [sum_const, nsmul_eq_mul] at hs
  have hSsub : S ⊆ Finset.Icc 1 ⌊L ^ (6300000000 : ℝ)⌋₊ := by
    intro A hA_mem
    have hAE : A ∈ E := (Finset.mem_filter.mp hA_mem).1
    have hf := Finset.mem_filter.mp (hE hAE)
    have hIcc := Finset.mem_Icc.mp hf.1
    exact Finset.mem_Icc.mpr ⟨hIcc.1, Nat.le_floor (hA A hIcc.1 hIcc.2 hf.2)⟩
  have hcn : S.card ≤ ⌊L ^ (6300000000 : ℝ)⌋₊ := by
    simpa [Nat.card_Icc] using Finset.card_le_card hSsub
  have hcount : (S.card : ℝ) ≤ L ^ (6300000000 : ℝ) :=
    (by exact_mod_cast hcn : (S.card : ℝ) ≤ ⌊L ^ (6300000000 : ℝ)⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hL.le _))
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcount hL.le)
  rw [boxTermE, norm_mul, norm_mul]
  apply (mul_le_mul (mul_le_mul hm' hn' (norm_nonneg _) zero_le_one) hs' (norm_nonneg _)
    (by dsimp [L]; positivity)).trans
  change 1 * L * (L ^ (6300000000 : ℝ) * L) ≤ L ^ (6300000002 : ℝ)
  have he : L ^ (1 : ℝ) * (L ^ (6300000000 : ℝ) * L ^ (1 : ℝ)) = L ^ (6300000002 : ℝ) := by
    have hp : 0 < L := hL
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  simpa using he.le

theorem central_boxes_E : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1 ≤ A → A ≤ N → InA N 7 (markLam N) A → 2 ≤ A ∧ (A : ℝ) ≤ (Real.log N) ^ (6300000000 : ℝ)) →
    ∀ E : Finset ℕ, E ⊆ family7 N →
    ∀ a b u v : ℕ, Ranges N (3 / 100) (1 / 32) a u a b u v →
    ∀ g : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, (if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then
      boxTermE N E a b u v g primeLog m n else 0)‖ ≤ K * N * (Real.log (N : ℝ)) ^ (-(109 / 100 : ℝ)) := by
  let d : ℝ := 6300000002
  obtain ⟨K, hK, hm⟩ := uniform_modes_E (G := 3 * d + 28) (by norm_num [d])
  refine ⟨K + 32, by linarith, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hm, box_with_height (d := d) (by norm_num [d]),
    hl.eventually_ge_atTop 1] with N hmode hbox hL
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  intro hA E hE a b u v hr g hg
  have hms := hmode (fun A h1 h2 hh => ⟨(hA A h1 h2 hh).1, mark_scales_cover N hp (hA A h1 h2 hh).2⟩)
    E hE a b u v hr g primeLog hg primeLog_bound
  obtain ⟨_, _, _, hmax, _, hb, _, hv, hprod⟩ := hr
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m * n ≤ N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans (by nlinarith only [Nat.cast_nonneg N (α := ℝ)] : (1 - (1 / 32 : ℝ)) * N ≤ N))
  have hc : (((Ioc a b).card : ℕ) : ℝ) * ((Ioc u v).card : ℝ) ≤ 4 * N := by
    simp only [Nat.card_Ioc]
    have h₁ : ((b - a : ℕ) : ℝ) ≤ 2 * a := by exact_mod_cast (Nat.sub_le b a).trans hb
    have h₂ : ((v - u : ℕ) : ℝ) ≤ 2 * u := by exact_mod_cast (Nat.sub_le v u).trans hv
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
  have h := hbox (Ioc a b) (Ioc u v) _ (K * N * L ^ (-(11 / 10 : ℝ))) (by positivity)
    (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1) (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
    hmn hc (fun m _ n hn => term_sup_E E hE hp (fun A h1 h2 h3 => (hA A h1 h2 h3).2) g hg hn) hms
  apply h.trans
  have he : L ^ (1 / 100 : ℝ) * L ^ (-(11 / 10 : ℝ)) = L ^ (-(109 / 100 : ℝ)) := by
    rw [← Real.rpow_add hp]; norm_num
  have he' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-7 : ℝ) ≤ -(109 / 100))
  change L ^ (1 / 100 : ℝ) * (K * N * L ^ (-(11 / 10 : ℝ))) + 32 * N * L ^ (-7 : ℝ) ≤
    (K + 32) * N * L ^ (-(109 / 100 : ℝ))
  calc _ = K * N * (L ^ (1 / 100 : ℝ) * L ^ (-(11 / 10 : ℝ))) + 32 * N * L ^ (-7 : ℝ) := by ring
       _ ≤ _ := by rw [he]; nlinarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 32 * (N : ℝ) by positivity)]

private theorem clip_eq_E {N a b x y n : ℕ} (g : ℕ → ℂ) (hs : n ∈ Ioc a b) (hb : n ∈ Ioc x y) :
    clipped N a b g n = clipped N x y g n := by
  simp only [clipped, supported, (mem_Ioc.mp hs).1, (mem_Ioc.mp hs).2,
    (mem_Ioc.mp hb).1, (mem_Ioc.mp hb).2, true_and]

private theorem centerBoxTermE_on_side {N a b u v d r : ℕ} (E : Finset ℕ) (g c : ℕ → ℂ)
    (hd : d ∈ Ioc (Ucut N) N) (hr : r ∈ Ioc (Vcut N) N) (hd' : d ∈ Ioc a b) (hr' : r ∈ Ioc u v) :
    centerBoxTermE N E (Ucut N) N (Vcut N) N g c d r = centerBoxTermE N E a b u v g c d r := by
  unfold centerBoxTermE boxTermE
  rw [clip_eq_E muC hd hd', clip_eq_E g hr hr']

theorem center_spectral_sum_E : ∀ᶠ N : ℕ in atTop, ∀ (K : ℝ), 0 ≤ K → ∀ (E : Finset ℕ) (g c : ℕ → ℂ),
    (∀ a b u v : ℕ, b ≤ N → v ≤ N → Ranges N (3 / 100) (1 / 32) a u a b u v →
      ‖∑ d ∈ Ioc a b, ∑ r ∈ Ioc u v, centerBoxTermE N E a b u v g c d r‖ ≤
        K * N * (Real.log (N : ℝ)) ^ (-(109 / 100 : ℝ))) →
    ‖∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N, centerBoxTermE N E (Ucut N) N (Vcut N) N g c d r‖ ≤
      (256 * (1 / Real.log 2 + 1) * K) * N * (Real.log (N : ℝ)) ^ (-(9 / 100 : ℝ)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [spectral_ranges, hl.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with N hs hL hN
  intro K _hK E g c hb
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  have hπ : L / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * L := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
  have hb' (p : Box) (hp : p ∈ boxes N) :
      ‖∑ d ∈ side (Ucut N) N p.1, ∑ r ∈ side (Vcut N) N p.2,
          centerBoxTermE N E (Ucut N) N (Vcut N) N g c d r‖ ≤
      K * N * L ^ (-(109 / 100 : ℝ)) := by
    obtain ⟨hd, hr, hp'⟩ := hs p hp
    have he : (∑ d ∈ side (Ucut N) N p.1, ∑ r ∈ side (Vcut N) N p.2,
        centerBoxTermE N E (Ucut N) N (Vcut N) N g c d r) =
      ∑ d ∈ side (Ucut N) N p.1, ∑ r ∈ side (Vcut N) N p.2, centerBoxTermE N E
        (leftEnd (Ucut N) p.1) (rightEnd N p.1) (leftEnd (Vcut N) p.2) (rightEnd N p.2) g c d r := by
      apply sum_congr rfl; intro d hd'
      apply sum_congr rfl; intro r hr'
      exact centerBoxTermE_on_side E g c (mem_filter.mp hd').1 (mem_filter.mp hr').1 (hd ▸ hd') (hr ▸ hr')
    rw [he, hd, hr]
    exact hb _ _ _ _ (min_le_left ..) (min_le_left ..) hp'
  have hsum := sum_norm_le hN (centerBoxTermE N E (Ucut N) N (Vcut N) N g c)
    (fun _ _ _ _ hn => ite_eq_right hn) (by positivity) hb'
  apply hsum.trans
  change 256 * (L / Real.log 2 + 1) * (K * N * L ^ (-(109 / 100 : ℝ))) ≤ _
  calc _ ≤ 256 * ((1 / Real.log 2 + 1) * L) * (K * N * L ^ (-(109 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) (by positivity)
       _ = (256 * (1 / Real.log 2 + 1) * K) * N * (L * L ^ (-(109 / 100 : ℝ))) := by ring
       _ = _ := by
         congr 1
         conv_lhs => lhs; rw [← Real.rpow_one L]
         rw [← Real.rpow_add hp]; norm_num [L]

lemma center_marks_E (N : ℕ) (E : Finset ℕ) (w : ℕ) :
    (primeCenterF N E w : ℂ) = if N ≤ 4 * w ∧ 4 * w ≤ 3 * N then
      ∑ A ∈ divisorMarksE E (N - w), primeLog ((N - w) / A) else 0 := by
  rw [primeCenterF]
  by_cases win : N ≤ 4 * w ∧ 4 * w ≤ 3 * N
  · rw [ite_eq_left win, ite_eq_left win, divisorMarksE, Finset.sum_filter, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro a _
    by_cases d : a ∣ N - w <;> by_cases p : ((N - w) / a).Prime <;> simp [primeLog, d, p]
  · simp [win]

theorem tailTerm_eq_boxTerm_E {N a b u v m n : ℕ} (E : Finset ℕ)
    (hc : primeCenterF N E (m * n) ≠ 0 → m.Coprime N ∧ n.Coprime N)
    (hm : m ∈ Ioc a b) (hn : n ∈ Ioc u v) :
    (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) E m n : ℂ) =
    if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then
      boxTermE N E a b u v (betaTail N) primeLog m n else 0 := by
  have mp : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
  have np : 0 < n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  have cf := center_marks_E N E (m * n)
  by_cases win : N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N
  · rw [ite_eq_left win] at cf ⊢
    unfold boxTermE
    rw [← cf]
    by_cases hF : primeCenterF N E (m * n) = 0
    · simp [tailTerm, hF]
    obtain ⟨cm, cn⟩ := hc hF
    have eq₁ : clipped N a b muC m = muC m * (roughInd ⌊sharpCut N⌋₊ m : ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ m
      · have s : supported N a b m := ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2, cm, (rough_iff mp).mp r⟩
        simp [clipped, s, roughInd, r]
      · have s : ¬ supported N a b m := fun h => r ((rough_iff mp).mpr h.2.2.2)
        simp [clipped, s, roughInd, r]
    have eq₂ : clipped N u v (betaTail N) n = betaTail N n * (roughInd ⌊sharpCut N⌋₊ n : ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ n
      · have s : supported N u v n := ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2, cn, (rough_iff np).mp r⟩
        simp [clipped, s, roughInd, r]
      · have s : ¬ supported N u v n := fun h => r ((rough_iff np).mpr h.2.2.2)
        simp [clipped, s, roughInd, r]
    rw [eq₁, eq₂, tailTerm, rough_mul]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTerm, primeCenterF, win]

theorem seven_mark_cap_unif : ∀ᶠ N : ℕ in atTop, ∀ a, 1 ≤ a → a ≤ N → InA N 7 (markLam N) a →
    2 ≤ a ∧ (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [family_seven, hl.eventually_ge_atTop 1, eventually_ge_atTop (3 : ℕ)] with N hF hL hN
  intro a ha _ hA
  have hd : ∀ i j : Fin 7, i ≠ j → Disjoint (markSet N 7 (markLam N) i) (markSet N 7 (markLam N) j) :=
    fun i j hij => MinRed.markSet_disjoint hF (by norm_num) hN hij
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hd a).mp hA
  have hmark (i : Fin 7) := MinRed.mem_markSet.mp (hf i)
  have hlow := (hmark 0).2.1.two_le.trans (Nat.le_of_dvd ha (hfa ▸ dvd_prod_of_mem f (mem_univ 0)))
  refine ⟨hlow, ?_⟩
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hp := zero_lt_one.trans_le hL
  let e (i : Fin 7) := 2 * (7 : ℝ) ^ (i : ℕ) * (91105 / 4)
  have hup (i : Fin 7) : (f i : ℝ) ≤ L ^ (e i) := by
    apply (hmark i).2.2.2.2.trans
    rw [Real.rpow_def_of_pos hp]
    apply le_of_eq; congr 1
    simp only [markLam, Nat.add_sub_cancel, e, L]; ring
  rw [hfa, Nat.cast_prod]
  calc _ ≤ ∏ i : Fin 7, L ^ (e i) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hup i)
       _ = L ^ (∑ i : Fin 7, e i) := (Real.rpow_sum_of_pos hp ..).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [e, Fin.sum_univ_succ, Fin.val_succ])

theorem family7_props : ∀ᶠ N : ℕ in atTop, ∀ a ∈ family7 N,
    0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  filter_upwards [seven_mark_cap_unif, family_seven, eventually_ge_atTop (3 : ℕ)] with N hcap hF hN
  intro a ha
  obtain ⟨haIcc, haInA⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp haIcc
  have hd : ∀ i j : Fin 7, i ≠ j → Disjoint (markSet N 7 (markLam N) i) (markSet N 7 (markLam N) j) :=
    fun i j hij => MinRed.markSet_disjoint hF (by norm_num) hN hij
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hd a).mp haInA
  have hcop : a.Coprime N := by
    rw [hfa]
    refine Nat.Coprime.prod_left fun i _ => ?_
    have hi := MinRed.mem_markSet.mp (hf i)
    exact hi.2.1.coprime_iff_not_dvd.mpr hi.2.2.1
  exact ⟨by omega, hcop, (hcap a ha1 haN haInA).2⟩

theorem remainder_bound_E : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ E : Finset ℕ, E ⊆ family7 N →
      |remaining N ⌊sharpCut N⌋₊ E| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(9 / 100 : ℝ)) := by
  obtain ⟨K, hK, hboxes⟩ := central_boxes_E
  refine ⟨256 * (1 / Real.log 2 + 1) * K, by positivity, ?_⟩
  filter_upwards [hboxes, seven_mark_cap_unif, center_spectral_sum_E,
    F_small_masks 6300000000, family7_props] with N hb hc hs cop hf7
  intro E hE
  have hE_props : ∀ a ∈ E, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ (Real.log N) ^ (6300000000 : ℝ) :=
    fun a ha => hf7 a (hE ha)
  have hg (n : ℕ) (hn : n ≤ N) : ‖betaTail N n‖ ≤ Real.log N := by
    rcases n.eq_zero_or_pos with rfl | hn'
    · simp [betaTail, tail, Real.log_natCast_nonneg]
    · exact betaTail_bound hn hn'
  have hspec := hs K hK.le E (betaTail N) primeLog
    (fun a b u v _ hv hr => hb hc E hE a b u v hr (betaTail N)
      (fun n hn => hg n ((Finset.mem_Ioc.mp hn).2.trans hv)))
  have re : (remaining N ⌊sharpCut N⌋₊ E : ℂ) =
      ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
        centerBoxTermE N E (Ucut N) N (Vcut N) N (betaTail N) primeLog d r := by
    unfold remaining
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    exact tailTerm_eq_boxTerm_E E
      (fun hF => (cop E hE_props (d * r) hF).2 d r rfl
        (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hr).1) hd hr
  rw [← re, Complex.norm_real, Real.norm_eq_abs] at hspec
  exact hspec

theorem finiteMain_lower_E : ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ family7 N →
    (3 / 8 : ℝ) * (N : ℝ) * massWeight N E ≤ finiteMain N E := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₁ := ht.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))
  have h₂ := ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h₁.and h₂)
  have hpow := (isLittleO_log_rpow_rpow_atTop (6300000000 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound zero_lt_one
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * max 1 Y)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow, hs, hlog, family7_props] with N hp hs _hL hf7
  intro E hE
  change 4 * max 1 Y ≤ Real.sqrt N at hs
  have hNN := Nat.cast_nonneg (α := ℝ) N
  have hsize : (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ≤ Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg N) _),
      abs_of_nonneg (Real.rpow_nonneg hNN _), one_mul, Real.sqrt_eq_rpow] using hp
  unfold finiteMain massWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨haposN, _, hasize⟩ := hf7 a (hE ha)
  have hapos : (0 : ℝ) < a := by exact_mod_cast haposN
  have ha' : (a : ℝ) ≤ Real.sqrt N := hasize.trans hsize
  let x := (N : ℝ) / (4 * a)
  have hx : max 1 Y ≤ x := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * a)).2
    have hmx : (0 : ℝ) ≤ max 1 Y := le_trans zero_le_one (le_max_left ..)
    have h1 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left ha' hmx
    nlinarith [Real.sq_sqrt hNN]
  have hx' : Y ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hx)
  have h₃ := (lt_div_iff₀ (show 0 < 3 * x by positivity)).mp (hY (3 * x) (by linarith)).1
  have h₄ := (div_lt_iff₀ hxpos).mp (hY x hx').2
  have hdiff : 3 / 2 * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta x := by linarith
  have hS0nn : 0 ≤ S0 (N * a) := (by positivity [C2_pos] : 0 ≤ 2 * C2).trans (singular_lb (N * a))
  calc (3 / 8 : ℝ) * N * (S0 (N * a) / a) = S0 (N * a) * (3 / 2 * x) := by dsimp [x]; ring
       _ ≤ S0 (N * a) * (Chebyshev.theta (3 * x) - Chebyshev.theta x) :=
           mul_le_mul_of_nonneg_left hdiff hS0nn
       _ = S0 (N * a) * (Chebyshev.theta (3 * ((N : ℝ) / (4 * a))) - Chebyshev.theta ((N : ℝ) / (4 * a))) := by rfl

private def ppMang (n : ℕ) : ℝ :=
  vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0

private lemma ppMang_nonneg (n : ℕ) : 0 ≤ ppMang n := by
  by_cases hp : n.Prime
  · simp [ppMang, hp, vonMangoldt_apply_prime hp]
  · simp [ppMang, hp, vonMangoldt_nonneg]

private lemma sum_ppMang_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ppMang n ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have h0 : ppMang 0 = 0 := by simp [ppMang]
  have hsub : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum0 : ∑ n ∈ Finset.Icc 1 N, ppMang n = ∑ n ∈ Finset.Icc 0 N, ppMang n := by
    rw [hsub, Finset.sum_insert (by simp), h0, zero_add]
  have hpsi : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 0 N, vonMangoldt n := by
    simpa [Nat.floor_natCast] using Chebyshev.psi_eq_sum_Icc (N : ℝ)
  have hth : Chebyshev.theta (N : ℝ) = ∑ n ∈ (Finset.Icc 0 N).filter Nat.Prime, Real.log (n : ℝ) := by
    simpa [Nat.floor_natCast] using Chebyshev.theta_eq_sum_Icc (N : ℝ)
  rw [hsum0]
  have heq : ∑ n ∈ Finset.Icc 0 N, ppMang n = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
    simp only [ppMang, Finset.sum_sub_distrib, hpsi, hth, ← Finset.sum_filter]
  rw [heq]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

theorem finiteMang_badSet_small : ∀ᶠ N : ℕ in atTop,
    finiteMang N (badSet N) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (isLittleO_log_rpow_rpow_atTop (6300000003 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [family7_props, tendsto_natCast_atTop_atTop.eventually hpow,
    hl.eventually_gt_atTop 1, eventually_ge_atTop (4 : ℕ)] with N hf7 hp hL hN4
  let L : ℝ := Real.log (N : ℝ)
  change 1 < L at hL
  have hLpos : 0 < L := by linarith
  have hN1 : 1 ≤ N := by omega
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h4N : (4 : ℝ) * L ^ (6300000003 : ℝ) ≤ Real.sqrt N := by
    change ‖Real.log (N : ℝ) ^ (6300000003 : ℝ)‖ ≤ (1 / 4 : ℝ) * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hNnn _), ← Real.sqrt_eq_rpow] at hp
    change L ^ (6300000003 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt N at hp
    linarith
  have hsingle : ∀ a ∈ badSet N,
      ∑ v ∈ (Finset.Icc 1 N).filter (fun v : ℕ => (N : ℝ) / 4 ≤ v ∧ (v : ℝ) ≤ 3 * N / 4 ∧ a ∣ N - v),
        vonMangoldt v * vonMangoldt ((N - v) / a) ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 := by
    intro a ha
    have haF : a ∈ family7 N := (Finset.mem_filter.mp ha).1
    have hnob : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + a * q := (Finset.mem_filter.mp ha).2
    have hapos : 0 < a := (hf7 a haF).1
    let S := (Finset.Icc 1 N).filter (fun v : ℕ => (N : ℝ) / 4 ≤ v ∧ (v : ℝ) ≤ 3 * N / 4 ∧ a ∣ N - v)
    have hterm : ∀ v ∈ S, vonMangoldt v * vonMangoldt ((N - v) / a) ≤ L * (ppMang v + ppMang ((N - v) / a)) := by
      intro v hv
      obtain ⟨hvIcc, _, hvhi, hdvd⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv1, hvN⟩ := Finset.mem_Icc.mp hvIcc
      let q := (N - v) / a
      have haq : a * q = N - v := Nat.mul_div_cancel' hdvd
      have h4v : 4 * v ≤ 3 * N := by
        have : (4 : ℝ) * v ≤ 3 * N := by linarith
        exact_mod_cast this
      have hqpos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hapos
      have hqN : q ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
      have hLv : vonMangoldt v ≤ L :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast hvN))
      have hLq : vonMangoldt q ≤ L :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hqN))
      have hnotboth : ¬ v.Prime ∨ ¬ q.Prime := by
        by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        exact hnob ⟨v, q, hboth.1, hboth.2, by omega⟩
      rcases hnotboth with hnv | hnq
      · have hv_pp : vonMangoldt v = ppMang v := by simp [ppMang, hnv]
        calc vonMangoldt v * vonMangoldt q = ppMang v * vonMangoldt q := by rw [hv_pp]
          _ ≤ ppMang v * L := mul_le_mul_of_nonneg_left hLq (ppMang_nonneg v)
          _ = L * ppMang v := mul_comm _ _
          _ ≤ L * (ppMang v + ppMang q) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ppMang_nonneg q)) hLpos.le
      · have hq_pp : vonMangoldt q = ppMang q := by simp [ppMang, hnq]
        calc vonMangoldt v * vonMangoldt q = vonMangoldt v * ppMang q := by rw [hq_pp]
          _ ≤ L * ppMang q := mul_le_mul_of_nonneg_right hLv (ppMang_nonneg q)
          _ ≤ L * (ppMang v + ppMang q) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ppMang_nonneg v)) hLpos.le
    have hsum1 : ∑ v ∈ S, ppMang v ≤ ∑ v ∈ Finset.Icc 1 N, ppMang v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => ppMang_nonneg _
    have hinj : Set.InjOn (fun v => (N - v) / a) (S : Set ℕ) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 := Finset.mem_filter.mp hv₁
      have h2 := Finset.mem_filter.mp hv₂
      have hv₁N : v₁ ≤ N := (Finset.mem_Icc.mp h1.1).2
      have hv₂N : v₂ ≤ N := (Finset.mem_Icc.mp h2.1).2
      have hmul : a * ((N - v₁) / a) = a * ((N - v₂) / a) := congrArg (a * ·) heq
      rw [Nat.mul_div_cancel' h1.2.2.2, Nat.mul_div_cancel' h2.2.2.2] at hmul
      omega
    have himg : S.image (fun v => (N - v) / a) ⊆ Finset.Icc 1 N := by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hvIcc, _, hvhi, hdvd⟩ := Finset.mem_filter.mp hv
      have haq : a * ((N - v) / a) = N - v := Nat.mul_div_cancel' hdvd
      have h4v : 4 * v ≤ 3 * N := by
        have : (4 : ℝ) * v ≤ 3 * N := by linarith
        exact_mod_cast this
      have hq1 : 1 ≤ (N - v) / a := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hapos
      exact Finset.mem_Icc.mpr ⟨hq1, (Nat.div_le_self ..).trans (Nat.sub_le ..)⟩
    have hsum2 : ∑ v ∈ S, ppMang ((N - v) / a) ≤ ∑ v ∈ Finset.Icc 1 N, ppMang v := by
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => ppMang_nonneg _
    have hpp := sum_ppMang_le hN1
    calc ∑ v ∈ S, vonMangoldt v * vonMangoldt ((N - v) / a)
        ≤ ∑ v ∈ S, L * (ppMang v + ppMang ((N - v) / a)) := Finset.sum_le_sum hterm
      _ = L * (∑ v ∈ S, ppMang v + ∑ v ∈ S, ppMang ((N - v) / a)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ L * (2 * Real.sqrt (N : ℝ) * L + 2 * Real.sqrt (N : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (add_le_add (hsum1.trans hpp) (hsum2.trans hpp)) hLpos.le
      _ = 4 * Real.sqrt (N : ℝ) * L ^ 2 := by ring
  have hcard : ((badSet N).card : ℝ) ≤ L ^ (6300000000 : ℝ) := by
    have hsub : badSet N ⊆ Finset.Icc 1 ⌊L ^ (6300000000 : ℝ)⌋₊ := by
      intro a ha
      have haF : a ∈ family7 N := (Finset.mem_filter.mp ha).1
      exact Finset.mem_Icc.mpr ⟨(hf7 a haF).1, Nat.le_floor (hf7 a haF).2.2⟩
    have hc : (badSet N).card ≤ ⌊L ^ (6300000000 : ℝ)⌋₊ := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact (by exact_mod_cast hc : ((badSet N).card : ℝ) ≤ ⌊L ^ (6300000000 : ℝ)⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hLpos.le _))
  unfold finiteMang
  calc ∑ a ∈ badSet N, ∑ v ∈ (Finset.Icc 1 N).filter
          (fun v : ℕ => (N : ℝ) / 4 ≤ v ∧ (v : ℝ) ≤ 3 * N / 4 ∧ a ∣ N - v),
          vonMangoldt v * vonMangoldt ((N - v) / a)
      ≤ ∑ _a ∈ badSet N, (4 * Real.sqrt (N : ℝ) * L ^ 2) := Finset.sum_le_sum hsingle
    _ = ((badSet N).card : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L ^ (6300000000 : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 * L ^ (6300000003 : ℝ)) * Real.sqrt (N : ℝ) * L ^ (-(1 : ℝ)) := by
        have hpow_eq : L ^ (6300000000 : ℝ) * L ^ 2 = L ^ (6300000003 : ℝ) * L ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        calc L ^ (6300000000 : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2)
            = 4 * Real.sqrt (N : ℝ) * (L ^ (6300000000 : ℝ) * L ^ 2) := by ring
          _ = 4 * Real.sqrt (N : ℝ) * (L ^ (6300000003 : ℝ) * L ^ (-(1 : ℝ))) := by rw [hpow_eq]
          _ = (4 * L ^ (6300000003 : ℝ)) * Real.sqrt (N : ℝ) * L ^ (-(1 : ℝ)) := by ring
    _ ≤ (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * L ^ (-(1 : ℝ)) := by gcongr
    _ = (N : ℝ) * L ^ (-(1 : ℝ)) := by rw [Real.mul_self_sqrt hNnn]

theorem badSet_reciprocal_small :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∑ a ∈ badSet N, (1 : ℝ) / (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (-(1 / 20 : ℝ)) := by
  obtain ⟨C, hC, hrem⟩ := remainder_bound_E
  have hC2p : 0 < 2 * C2 := by positivity [C2_pos]
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 25)).comp hl
  filter_upwards [GoldbachFewMultiples.comparison_margin (99 / 100 : ℝ) 6300000000 (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    family7_props, hrem, finiteMain_lower_E, finiteMang_badSet_small,
    hl.eventually_gt_atTop 1, hpow.eventually_ge_atTop (4 * (C + 1) / (2 * C2)),
    eventually_ge_atTop (1 : ℕ)] with N hcmp hf7 hR hmain hmang hL hbig hN1
  intro he
  let L : ℝ := Real.log (N : ℝ)
  change 1 < L at hL
  change 4 * (C + 1) / (2 * C2) ≤ L ^ (1 / 25 : ℝ) at hbig
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbad_sub : badSet N ⊆ family7 N := Finset.filter_subset ..
  have hprops : ∀ a ∈ badSet N, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ L ^ (6300000000 : ℝ) :=
    fun a ha => hf7 a (hbad_sub ha)
  have hc := hcmp (badSet N) he hprops
  have hm := hmain (badSet N) hbad_sub
  have hr := (abs_le.mp (hR (badSet N) hbad_sub)).1
  unfold sharpCut at hr
  have hLpow : L ^ (-(1 : ℝ)) ≤ L ^ (-(9 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hmang' : finiteMang N (badSet N) ≤ N * L ^ (-(9 / 100 : ℝ)) :=
    hmang.trans (mul_le_mul_of_nonneg_left hLpow hNpos.le)
  have hremN : (1 / 4 : ℝ) * (N : ℝ) * massWeight N (badSet N) ≤
      (C + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ)) := by
    linarith only [hc, hm, hr, hmang']
  have hmass : massWeight N (badSet N) ≤ 4 * (C + 1) * L ^ (-(9 / 100 : ℝ)) := by
    have h4N : 0 < (1 / 4 : ℝ) * (N : ℝ) := by positivity
    nlinarith
  have hrec : ∑ a ∈ badSet N, (1 : ℝ) / (a : ℝ) ≤
      (4 * (C + 1) / (2 * C2)) * L ^ (-(9 / 100 : ℝ)) := by
    have h1 := (reciprocal_mass N (badSet N)).trans hmass
    rw [← le_div_iff₀' hC2p] at h1
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
  apply hrec.trans
  calc (4 * (C + 1) / (2 * C2)) * L ^ (-(9 / 100 : ℝ))
      ≤ L ^ (1 / 25 : ℝ) * L ^ (-(9 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hLpos.le _)
    _ = L ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hLpos]; norm_num

end
end GoldbachCor110
