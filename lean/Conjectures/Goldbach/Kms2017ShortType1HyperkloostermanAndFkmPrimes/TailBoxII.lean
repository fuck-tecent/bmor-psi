import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.BoxBounds
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailCuts

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation/BoxBounds.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Control both grouped factors by complementary lower bounds.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma long_box_II {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (hj : j ≤ 3) (Z X' : ℕ) (_hZ : Z ≤ X')
    (eu ev : Fin j → ℕ) (r : Fin j) (Su Sv : Finset (Fin j))
    (hMlarge : X' < p * ((∏ i ∈ Su, 2 ^ (eu i)) * (∏ i ∈ Sv, 2 ^ (ev i))))
    (hNlarge : X' < p * ((∏ i ∈ Suᶜ, 2 ^ (eu i)) * (∏ i ∈ Svᶜ, 2 ^ (ev i))))
    {C_d ε : ℝ} (hCd : 1 ≤ C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    let M : ℕ := (∏ i ∈ Su, 2 ^ (eu i)) * (∏ i ∈ Sv, 2 ^ (ev i))
    let N : ℕ := (∏ i ∈ Suᶜ, 2 ^ (eu i)) * (∏ i ∈ Svᶜ, 2 ^ (ev i))
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (1 + Real.log (p : ℝ)) ^ 2 *
        (4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
          4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by
  intro M N
  change X' < p * M at hMlarge
  change X' < p * N at hNlarge
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hM_pos : 1 ≤ M := Nat.mul_pos
    (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  have hN_pos : 1 ≤ N := Nat.mul_pos
    (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  let BA := Fintype.piFinset (fun i : {i : Fin j // i ∈ Su} => dyad Z (eu i.1)) ×ˢ
            Fintype.piFinset (fun i : {i : Fin j // i ∈ Sv} => dyad X' (ev i.1))
  let BB := Fintype.piFinset (fun i : {i : Fin j // i ∈ Suᶜ} => dyad Z (eu i.1)) ×ˢ
            Fintype.piFinset (fun i : {i : Fin j // i ∈ Svᶜ} => dyad X' (ev i.1))
  let prodA : (({i : Fin j // i ∈ Su} → ℕ) × ({i : Fin j // i ∈ Sv} → ℕ)) → ℕ :=
    fun q => (∏ i : {i : Fin j // i ∈ Su}, q.1 i) * (∏ i : {i : Fin j // i ∈ Sv}, q.2 i)
  let prodB : (({i : Fin j // i ∈ Suᶜ} → ℕ) × ({i : Fin j // i ∈ Svᶜ} → ℕ)) → ℕ :=
    fun q => (∏ i : {i : Fin j // i ∈ Suᶜ}, q.1 i) * (∏ i : {i : Fin j // i ∈ Svᶜ}, q.2 i)
  let wA : (({i : Fin j // i ∈ Su} → ℕ) × ({i : Fin j // i ∈ Sv} → ℕ)) → ℂ :=
    fun q => (((∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (q.1 i) : ℝ)) *
      (if h : r ∈ Sv then Real.log (q.2 ⟨r, h⟩ : ℝ) else 1) : ℝ) : ℂ)
  let wB : (({i : Fin j // i ∈ Suᶜ} → ℕ) × ({i : Fin j // i ∈ Svᶜ} → ℕ)) → ℂ :=
    fun q => (((∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (q.1 i) : ℝ)) *
      (if h : r ∈ Svᶜ then Real.log (q.2 ⟨r, h⟩ : ℝ) else 1) : ℝ) : ℂ)
  let I := Finset.Ico M (min p (128 * M))
  let J := Finset.Ico N (min p (128 * N))
  let α : ℕ → ℂ := fun m => ∑ q ∈ BA.filter (fun q => prodA q = m), wA q
  let β : ℕ → ℂ := fun n => ∑ q ∈ BB.filter (fun q => prodB q = n), wB q
  have hsum_eq : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
          (if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0) =
      ∑ m ∈ I, ∑ n ∈ J,
        if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0 := by
    have hsplit : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
          ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
            (if (∏ i, u i) * (∏ i, v i) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
            else 0) =
        ∑ qA ∈ BA, ∑ qB ∈ BB,
          if prodA qA * prodB qB ≤ X' then
            wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
          else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij (fun uv _ =>
          ((fun i : {i : Fin j // i ∈ Su} => uv.1 i.1, fun i : {i : Fin j // i ∈ Sv} => uv.2 i.1),
           (fun i : {i : Fin j // i ∈ Suᶜ} => uv.1 i.1, fun i : {i : Fin j // i ∈ Svᶜ} => uv.2 i.1)))
        ?_ ?_ ?_ ?_
      · intro uv huv
        have ⟨hu, hv⟩ := Finset.mem_product.mp huv
        rw [Fintype.mem_piFinset] at hu hv
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hu i.1), Fintype.mem_piFinset.mpr (fun i => hv i.1)⟩,
           Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hu i.1), Fintype.mem_piFinset.mpr (fun i => hv i.1)⟩⟩
      · intro uv₁ _ uv₂ _ heq
        refine Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_))
        · by_cases hi : i ∈ Su
          · exact congrFun (congrArg (fun x => x.1.1) heq) ⟨i, hi⟩
          · exact congrFun (congrArg (fun x => x.2.1) heq) ⟨i, Finset.mem_compl.mpr hi⟩
        · by_cases hi : i ∈ Sv
          · exact congrFun (congrArg (fun x => x.1.2) heq) ⟨i, hi⟩
          · exact congrFun (congrArg (fun x => x.2.2) heq) ⟨i, Finset.mem_compl.mpr hi⟩
      · intro q hq
        have ⟨hqA, hqB⟩ := Finset.mem_product.mp hq
        have ⟨hAu, hAv⟩ := Finset.mem_product.mp hqA
        have ⟨hBu, hBv⟩ := Finset.mem_product.mp hqB
        rw [Fintype.mem_piFinset] at hAu hAv hBu hBv
        refine ⟨(fun i => if hi : i ∈ Su then q.1.1 ⟨i, hi⟩ else q.2.1 ⟨i, Finset.mem_compl.mpr hi⟩,
                 fun i => if hi : i ∈ Sv then q.1.2 ⟨i, hi⟩ else q.2.2 ⟨i, Finset.mem_compl.mpr hi⟩), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
            Fintype.mem_piFinset.mpr (fun i => ?_)⟩
          · dsimp only
            by_cases hi : i ∈ Su
            · simp only [hi, ↓reduceDIte]; exact hAu ⟨i, hi⟩
            · simp only [hi, ↓reduceDIte]; exact hBu ⟨i, Finset.mem_compl.mpr hi⟩
          · dsimp only
            by_cases hi : i ∈ Sv
            · simp only [hi, ↓reduceDIte]; exact hAv ⟨i, hi⟩
            · simp only [hi, ↓reduceDIte]; exact hBv ⟨i, Finset.mem_compl.mpr hi⟩
        · refine Prod.ext (Prod.ext (funext (fun i => by simp [i.2])) (funext (fun i => by simp [i.2])))
            (Prod.ext (funext (fun i => by simp [Finset.mem_compl.mp i.2]))
              (funext (fun i => by simp [Finset.mem_compl.mp i.2])))
      · intro uv _
        have hpu : ∏ i : Fin j, uv.1 i =
            (∏ i : {i : Fin j // i ∈ Su}, uv.1 i.1) * (∏ i : {i : Fin j // i ∈ Suᶜ}, uv.1 i.1) := by
          rw [← Finset.prod_mul_prod_compl Su uv.1]
          congr 1
          · exact (Finset.prod_coe_sort Su uv.1).symm
          · exact (Finset.prod_coe_sort Suᶜ uv.1).symm
        have hpv : ∏ i : Fin j, uv.2 i =
            (∏ i : {i : Fin j // i ∈ Sv}, uv.2 i.1) * (∏ i : {i : Fin j // i ∈ Svᶜ}, uv.2 i.1) := by
          rw [← Finset.prod_mul_prod_compl Sv uv.2]
          congr 1
          · exact (Finset.prod_coe_sort Sv uv.2).symm
          · exact (Finset.prod_coe_sort Svᶜ uv.2).symm
        have hprod_eq : (∏ i, uv.1 i) * (∏ i, uv.2 i) =
            prodA (fun i : {i : Fin j // i ∈ Su} => uv.1 i.1, fun i : {i : Fin j // i ∈ Sv} => uv.2 i.1) *
            prodB (fun i : {i : Fin j // i ∈ Suᶜ} => uv.1 i.1, fun i : {i : Fin j // i ∈ Svᶜ} => uv.2 i.1) := by
          dsimp only [prodA, prodB]; rw [hpu, hpv]; ring
        have hmu_eq : ∏ i : Fin j, (ArithmeticFunction.moebius (uv.1 i) : ℝ) =
            (∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (uv.1 i.1) : ℝ)) *
            (∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (uv.1 i.1) : ℝ)) := by
          rw [← Finset.prod_mul_prod_compl Su (fun i => (ArithmeticFunction.moebius (uv.1 i) : ℝ))]
          congr 1
          · exact (Finset.prod_coe_sort Su (fun i => (ArithmeticFunction.moebius (uv.1 i) : ℝ))).symm
          · exact (Finset.prod_coe_sort Suᶜ (fun i => (ArithmeticFunction.moebius (uv.1 i) : ℝ))).symm
        have hlog_eq : Real.log (uv.2 r : ℝ) =
            (if h : r ∈ Sv then Real.log (uv.2 r : ℝ) else 1) *
            (if h : r ∈ Svᶜ then Real.log (uv.2 r : ℝ) else 1) := by
          by_cases hr : r ∈ Sv
          · have hrc : r ∉ Svᶜ := by simp [hr]
            simp [hr, hrc]
          · have hrc : r ∈ Svᶜ := Finset.mem_compl.mpr hr
            simp [hr, hrc]
        rw [hprod_eq]
        split_ifs with hle
        · dsimp only [wA, wB]
          rw [hmu_eq, hlog_eq]
          by_cases hr : r ∈ Sv
          · have hrc : r ∉ Svᶜ := by simp [hr]
            simp only [hr, hrc, ↓reduceDIte]
            apply congrArg₂ (· * ·)
            · rw [← Complex.ofReal_mul]; congr 1; ring
            · congr 1; rw [Nat.cast_mul, mul_assoc]
          · have hrc : r ∈ Svᶜ := Finset.mem_compl.mpr hr
            simp only [hr, hrc, ↓reduceDIte]
            apply congrArg₂ (· * ·)
            · rw [← Complex.ofReal_mul]; congr 1; ring
            · congr 1; rw [Nat.cast_mul, mul_assoc]
        · rfl
    rw [hsplit]
    have hboundsA : ∀ qA ∈ BA, M ≤ prodA qA ∧ prodA qA < 128 * M := by
      intro qA hqA
      have ⟨hAu, hAv⟩ := Finset.mem_product.mp hqA
      rw [Fintype.mem_piFinset] at hAu hAv
      have h1 : ∏ i ∈ Su, 2 ^ (eu i) ≤ ∏ i : {i : Fin j // i ∈ Su}, qA.1 i := by
        rw [← Finset.prod_coe_sort Su (fun i => 2 ^ (eu i))]
        exact Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hAu i)).1)
      have h2 : ∏ i ∈ Sv, 2 ^ (ev i) ≤ ∏ i : {i : Fin j // i ∈ Sv}, qA.2 i := by
        rw [← Finset.prod_coe_sort Sv (fun i => 2 ^ (ev i))]
        exact Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hAv i)).1)
      have h3 : ∏ i : {i : Fin j // i ∈ Su}, qA.1 i ≤ 2 ^ Su.card * ∏ i ∈ Su, 2 ^ (eu i) := by
        have hle := Finset.prod_le_prod (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Su} => qA.1 i)
          (g := fun i : {i : Fin j // i ∈ Su} => 2 * 2 ^ (eu i.1))
          (fun i _ => by have := (dyad_mem_bounds (hAu i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Su (fun i => 2 ^ (eu i))] at hle
        exact hle
      have h4 : ∏ i : {i : Fin j // i ∈ Sv}, qA.2 i ≤ 2 ^ Sv.card * ∏ i ∈ Sv, 2 ^ (ev i) := by
        have hle := Finset.prod_le_prod (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Sv} => qA.2 i)
          (g := fun i : {i : Fin j // i ∈ Sv} => 2 * 2 ^ (ev i.1))
          (fun i _ => by have := (dyad_mem_bounds (hAv i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Sv (fun i => 2 ^ (ev i))] at hle
        exact hle
      have hcard6 : Su.card + Sv.card ≤ 6 := by
        have hsu : Su.card ≤ j := by simpa using Finset.card_le_univ Su
        have hsv : Sv.card ≤ j := by simpa using Finset.card_le_univ Sv
        omega
      have hpow6 : 2 ^ Su.card * 2 ^ Sv.card ≤ 64 := by
        rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hcard6) (by norm_num)
      refine ⟨Nat.mul_le_mul h1 h2, ?_⟩
      have hmul : prodA qA ≤ (2 ^ Su.card * 2 ^ Sv.card) * M := by
        dsimp only [prodA, M]
        have := Nat.mul_le_mul h3 h4
        linarith [show (2 ^ Su.card * ∏ i ∈ Su, 2 ^ eu i) * (2 ^ Sv.card * ∏ i ∈ Sv, 2 ^ ev i) =
          (2 ^ Su.card * 2 ^ Sv.card) * ((∏ i ∈ Su, 2 ^ eu i) * (∏ i ∈ Sv, 2 ^ ev i)) by ring]
      have hle64 : prodA qA ≤ 64 * M := le_trans hmul (Nat.mul_le_mul_right M hpow6)
      omega
    have hboundsB : ∀ qB ∈ BB, N ≤ prodB qB ∧ prodB qB < 128 * N := by
      intro qB hqB
      have ⟨hBu, hBv⟩ := Finset.mem_product.mp hqB
      rw [Fintype.mem_piFinset] at hBu hBv
      have h1 : ∏ i ∈ Suᶜ, 2 ^ (eu i) ≤ ∏ i : {i : Fin j // i ∈ Suᶜ}, qB.1 i := by
        rw [← Finset.prod_coe_sort Suᶜ (fun i => 2 ^ (eu i))]
        exact Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hBu i)).1)
      have h2 : ∏ i ∈ Svᶜ, 2 ^ (ev i) ≤ ∏ i : {i : Fin j // i ∈ Svᶜ}, qB.2 i := by
        rw [← Finset.prod_coe_sort Svᶜ (fun i => 2 ^ (ev i))]
        exact Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hBv i)).1)
      have h3 : ∏ i : {i : Fin j // i ∈ Suᶜ}, qB.1 i ≤ 2 ^ Suᶜ.card * ∏ i ∈ Suᶜ, 2 ^ (eu i) := by
        have hle := Finset.prod_le_prod (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Suᶜ} => qB.1 i)
          (g := fun i : {i : Fin j // i ∈ Suᶜ} => 2 * 2 ^ (eu i.1))
          (fun i _ => by have := (dyad_mem_bounds (hBu i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Suᶜ (fun i => 2 ^ (eu i))] at hle
        exact hle
      have h4 : ∏ i : {i : Fin j // i ∈ Svᶜ}, qB.2 i ≤ 2 ^ Svᶜ.card * ∏ i ∈ Svᶜ, 2 ^ (ev i) := by
        have hle := Finset.prod_le_prod (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Svᶜ} => qB.2 i)
          (g := fun i : {i : Fin j // i ∈ Svᶜ} => 2 * 2 ^ (ev i.1))
          (fun i _ => by have := (dyad_mem_bounds (hBv i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Svᶜ (fun i => 2 ^ (ev i))] at hle
        exact hle
      have hcard6 : Suᶜ.card + Svᶜ.card ≤ 6 := by
        have hsu : Suᶜ.card ≤ j := by simpa using Finset.card_le_univ Suᶜ
        have hsv : Svᶜ.card ≤ j := by simpa using Finset.card_le_univ Svᶜ
        omega
      have hpow6 : 2 ^ Suᶜ.card * 2 ^ Svᶜ.card ≤ 64 := by
        rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hcard6) (by norm_num)
      refine ⟨Nat.mul_le_mul h1 h2, ?_⟩
      have hmul : prodB qB ≤ (2 ^ Suᶜ.card * 2 ^ Svᶜ.card) * N := by
        dsimp only [prodB, N]
        have := Nat.mul_le_mul h3 h4
        linarith [show (2 ^ Suᶜ.card * ∏ i ∈ Suᶜ, 2 ^ eu i) * (2 ^ Svᶜ.card * ∏ i ∈ Svᶜ, 2 ^ ev i) =
          (2 ^ Suᶜ.card * 2 ^ Svᶜ.card) * ((∏ i ∈ Suᶜ, 2 ^ eu i) * (∏ i ∈ Svᶜ, 2 ^ ev i)) by ring]
      have hle64 : prodB qB ≤ 64 * N := le_trans hmul (Nat.mul_le_mul_right N hpow6)
      omega
    have hfilt_eq : ∑ qA ∈ BA, ∑ qB ∈ BB,
          (if prodA qA * prodB qB ≤ X' then
            wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
          else 0) =
        ∑ qA ∈ BA.filter (fun qA => prodA qA ∈ I), ∑ qB ∈ BB.filter (fun qB => prodB qB ∈ J),
          if prodA qA * prodB qB ≤ X' then
            wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun qA hqA => ?_)
      rw [Finset.sum_filter]
      by_cases hA_in : prodA qA ∈ I
      · simp only [hA_in, ↓reduceIte]
        refine Finset.sum_congr rfl (fun qB hqB => ?_)
        by_cases hle : prodA qA * prodB qB ≤ X'
        · have hB_in : prodB qB ∈ J := by
            have hbB := hboundsB qB hqB
            have hbA := hboundsA qA hqA
            have hB_lt_p : prodB qB < p := by
              by_contra! h
              rw [mul_comm] at hMlarge
              exact hMlarge.not_ge ((Nat.mul_le_mul hbA.1 h).trans hle)

            exact Finset.mem_Ico.mpr ⟨hbB.1, Nat.lt_min.mpr ⟨hB_lt_p, hbB.2⟩⟩
          simp only [hle, hB_in, ↓reduceIte]
        · simp only [hle, ↓reduceIte, ite_self]
      · simp only [hA_in, ↓reduceIte]
        refine Finset.sum_eq_zero (fun qB hqB => ?_)
        by_cases hle : prodA qA * prodB qB ≤ X'
        · exfalso
          apply hA_in
          have hbA := hboundsA qA hqA
          have hbB := hboundsB qB hqB
          have hA_lt_p : prodA qA < p := by
            by_contra! h
            exact hNlarge.not_ge ((Nat.mul_le_mul h hbB.1).trans hle)

          exact Finset.mem_Ico.mpr ⟨hbA.1, Nat.lt_min.mpr ⟨hA_lt_p, hbA.2⟩⟩
        · simp only [hle, ↓reduceIte]
    rw [hfilt_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := prodA) (t := I) (fun _ h => (Finset.mem_filter.mp h).2)]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hinner : ∑ qA ∈ (BA.filter (fun qA => prodA qA ∈ I)).filter (fun qA => prodA qA = m),
          ∑ qB ∈ BB.filter (fun qB => prodB qB ∈ J),
            (if prodA qA * prodB qB ≤ X' then
              wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
            else 0) =
        ∑ n ∈ J,
          if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0 := by
      have hfib_A : (BA.filter (fun qA => prodA qA ∈ I)).filter (fun qA => prodA qA = m) =
          BA.filter (fun qA => prodA qA = m) := by
        ext qA; simp only [Finset.mem_filter]
        constructor; · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hm⟩, h2⟩
      rw [hfib_A]
      trans ∑ qA ∈ BA.filter (fun qA => prodA qA = m), ∑ n ∈ J,
          ∑ qB ∈ BB.filter (fun qB => prodB qB = n),
            (if m * n ≤ X' then
              wA qA * wB qB * normKl p (c * (m : ZMod p) * (n : ZMod p))
            else 0)
      · refine Finset.sum_congr rfl (fun qA hqA => ?_)
        have hpm : prodA qA = m := (Finset.mem_filter.mp hqA).2
        rw [← Finset.sum_fiberwise_of_maps_to (g := prodB) (t := J) (fun _ h => (Finset.mem_filter.mp h).2)]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hfib_B : (BB.filter (fun qB => prodB qB ∈ J)).filter (fun qB => prodB qB = n) =
            BB.filter (fun qB => prodB qB = n) := by
          ext qB; simp only [Finset.mem_filter]
          constructor; · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hn⟩, h2⟩
        rw [hfib_B]
        refine Finset.sum_congr rfl (fun qB hqB => ?_)
        rw [hpm, (Finset.mem_filter.mp hqB).2]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        split_ifs with hle
        · dsimp only [α, β]
          symm
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        · simp
    exact hinner
  rw [hsum_eq]
  have hI_bd : ∀ m ∈ I, 1 ≤ m ∧ m < p := by
    intro m hm; have h := Finset.mem_Ico.mp hm
    exact ⟨by omega, (Nat.lt_min.mp h.2).1⟩
  have hα_bd : ∀ m ∈ I, ‖α m‖ ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)) := by
    intro m hm
    have hmI := hI_bd m hm
    have hm_pos : 0 < m := hmI.1
    dsimp only [α]
    refine le_trans (norm_sum_le _ _) ?_
    have hw_le : ∀ qA ∈ BA.filter (fun qA => prodA qA = m), ‖wA qA‖ ≤ 1 + Real.log (p : ℝ) := by
      intro qA hqA
      have ⟨hAu, hAv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqA).1
      rw [Fintype.mem_piFinset] at hAv
      dsimp only [wA]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmu : |∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (qA.1 i) : ℝ)| ≤ 1 :=
        abs_prod_moebius_le_one Finset.univ qA.1
      have hlog : |(if h : r ∈ Sv then Real.log (qA.2 ⟨r, h⟩ : ℝ) else 1)| ≤ 1 + Real.log (p : ℝ) := by
        split_ifs with hr
        · have hvb := dyad_mem_bounds (hAv ⟨r, hr⟩)
          have h1 : (1 : ℝ) ≤ (qA.2 ⟨r, hr⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ qA.2 ⟨r, hr⟩ by omega)
          have h2 : Real.log (qA.2 ⟨r, hr⟩ : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) (by
              have hd : qA.2 ⟨r, hr⟩ ∣ m := by
                rw [← (Finset.mem_filter.mp hqA).2]
                exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem qA.2 (mem_univ _)) _
              exact_mod_cast (Nat.le_of_dvd hm_pos hd).trans hmI.2.le)
          rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith
        · rw [abs_one]; linarith
      calc |∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (qA.1 i) : ℝ)| *
            |(if h : r ∈ Sv then Real.log (qA.2 ⟨r, h⟩ : ℝ) else 1)|
          ≤ 1 * (1 + Real.log (p : ℝ)) := mul_le_mul hmu hlog (abs_nonneg _) zero_le_one
        _ = 1 + Real.log (p : ℝ) := one_mul _
    refine le_trans (Finset.sum_le_sum hw_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((BA.filter (fun qA => prodA qA = m)).card : ℝ) ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
      have hsub : BA.filter (fun qA => prodA qA = m) ⊆
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Su} => m.divisors) ×ˢ
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Sv} => m.divisors) := by
        intro qA hqA
        have hpm : prodA qA = m := (Finset.mem_filter.mp hqA).2
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
          Fintype.mem_piFinset.mpr (fun i => ?_)⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩
          rw [← hpm]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        · refine Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩
          rw [← hpm]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      have hc_nat : (BA.filter (fun qA => prodA qA = m)).card ≤
          (m.divisors.card) ^ (Su.card + Sv.card) := by
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_coe, Fintype.card_coe, ← pow_add]
      have hdiv1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩⟩
      have hcard6 : Su.card + Sv.card ≤ 6 := by
        have h1 : Su.card ≤ j := by simpa using Finset.card_le_univ Su
        have h2 : Sv.card ≤ j := by simpa using Finset.card_le_univ Sv
        omega
      have hc6 : ((BA.filter (fun qA => prodA qA = m)).card : ℝ) ≤ ((m.divisors.card : ℝ)) ^ 6 := by
        exact_mod_cast le_trans hc_nat (Nat.pow_le_pow_right hdiv1 hcard6)
      have hdm : (m.divisors.card : ℝ) ≤ C_d * (p : ℝ) ^ ε :=
        le_trans (hDiv m hm_pos) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmI.2.le) hε.le) (by linarith))
      calc ((BA.filter (fun qA => prodA qA = m)).card : ℝ)
          ≤ (m.divisors.card : ℝ) ^ 6 := hc6
        _ ≤ (C_d * (p : ℝ) ^ ε) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdm 6
        _ = C_d ^ 6 * ((p : ℝ) ^ ε) ^ 6 := mul_pow _ _ 6
        _ = C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul hp_pos.le]; congr 2; ring
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hβ_bd : ∀ n ∈ J, ‖β n‖ ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)) := by
    intro n hn
    have hnI := Finset.mem_Ico.mp hn
    have hn_pos : 0 < n := by omega
    have hn_lt_p : n < p := (Nat.lt_min.mp hnI.2).1
    dsimp only [β]
    refine le_trans (norm_sum_le _ _) ?_
    have hw_le : ∀ qB ∈ BB.filter (fun qB => prodB qB = n), ‖wB qB‖ ≤ 1 + Real.log (p : ℝ) := by
      intro qB hqB
      have ⟨_, hBv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqB).1
      rw [Fintype.mem_piFinset] at hBv
      dsimp only [wB]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmu : |∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (qB.1 i) : ℝ)| ≤ 1 :=
        abs_prod_moebius_le_one Finset.univ qB.1
      have hlog : |(if h : r ∈ Svᶜ then Real.log (qB.2 ⟨r, h⟩ : ℝ) else 1)| ≤ 1 + Real.log (p : ℝ) := by
        split_ifs with hr
        · have hvb := dyad_mem_bounds (hBv ⟨r, hr⟩)
          have h1 : (1 : ℝ) ≤ (qB.2 ⟨r, hr⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ qB.2 ⟨r, hr⟩ by omega)
          have h2 : Real.log (qB.2 ⟨r, hr⟩ : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) (by
              have hd : qB.2 ⟨r, hr⟩ ∣ n := by
                rw [← (Finset.mem_filter.mp hqB).2]
                exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem qB.2 (mem_univ _)) _
              exact_mod_cast (Nat.le_of_dvd hn_pos hd).trans hn_lt_p.le)
          rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith
        · rw [abs_one]; linarith
      calc |∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (qB.1 i) : ℝ)| *
            |(if h : r ∈ Svᶜ then Real.log (qB.2 ⟨r, h⟩ : ℝ) else 1)|
          ≤ 1 * (1 + Real.log (p : ℝ)) := mul_le_mul hmu hlog (abs_nonneg _) zero_le_one
        _ = 1 + Real.log (p : ℝ) := one_mul _
    refine le_trans (Finset.sum_le_sum hw_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((BB.filter (fun qB => prodB qB = n)).card : ℝ) ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
      have hsub : BB.filter (fun qB => prodB qB = n) ⊆
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Suᶜ} => n.divisors) ×ˢ
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Svᶜ} => n.divisors) := by
        intro qB hqB
        have hpn : prodB qB = n := (Finset.mem_filter.mp hqB).2
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
          Fintype.mem_piFinset.mpr (fun i => ?_)⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hn_pos.ne'⟩
          rw [← hpn]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        · refine Nat.mem_divisors.mpr ⟨?_, hn_pos.ne'⟩
          rw [← hpn]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      have hc_nat : (BB.filter (fun qB => prodB qB = n)).card ≤
          (n.divisors.card) ^ (Suᶜ.card + Svᶜ.card) := by
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_coe, Fintype.card_coe, ← pow_add]
      have hdiv1 : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn_pos.ne'⟩⟩
      have hcard6 : Suᶜ.card + Svᶜ.card ≤ 6 := by
        have h1 : Suᶜ.card ≤ j := by simpa using Finset.card_le_univ Suᶜ
        have h2 : Svᶜ.card ≤ j := by simpa using Finset.card_le_univ Svᶜ
        omega
      have hc6 : ((BB.filter (fun qB => prodB qB = n)).card : ℝ) ≤ ((n.divisors.card : ℝ)) ^ 6 := by
        exact_mod_cast le_trans hc_nat (Nat.pow_le_pow_right hdiv1 hcard6)
      have hdn : (n.divisors.card : ℝ) ≤ C_d * (p : ℝ) ^ ε :=
        le_trans (hDiv n hn_pos) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_lt_p.le) hε.le) (by linarith))
      calc ((BB.filter (fun qB => prodB qB = n)).card : ℝ)
          ≤ (n.divisors.card : ℝ) ^ 6 := hc6
        _ ≤ (C_d * (p : ℝ) ^ ε) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdn 6
        _ = C_d ^ 6 * ((p : ℝ) ^ ε) ^ 6 := mul_pow _ _ 6
        _ = C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul hp_pos.le]; congr 2; ring
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hhyp := long_II_hyperbola hc X' I hI_bd N (min p (128 * N)) (Nat.min_le_left _ _)
    α β (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)))
    (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)))
    (by positivity) (by positivity) hα_bd hβ_bd
  have hI_card : (I.card : ℝ) ≤ 128 * (M : ℝ) := by
    dsimp only [I]; rw [Nat.card_Ico]; exact_mod_cast (show min p (128 * M) - M ≤ 128 * M by omega)
  have hJ_card : (J.card : ℝ) ≤ 128 * (N : ℝ) := by
    dsimp only [J]; rw [Nat.card_Ico]; exact_mod_cast (show min p (128 * N) - N ≤ 128 * N by omega)
  have hsqI : Real.sqrt (I.card : ℝ) ≤ 16 * Real.sqrt (M : ℝ) := by
    calc Real.sqrt (I.card : ℝ) ≤ Real.sqrt (128 * (M : ℝ)) := Real.sqrt_le_sqrt hI_card
      _ ≤ Real.sqrt (256 * (M : ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
      _ = Real.sqrt (16 ^ 2 * (M : ℝ)) := by norm_num
      _ = 16 * Real.sqrt (M : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqJ : Real.sqrt (J.card : ℝ) ≤ 16 * Real.sqrt (N : ℝ) := by
    calc Real.sqrt (J.card : ℝ) ≤ Real.sqrt (128 * (N : ℝ)) := Real.sqrt_le_sqrt hJ_card
      _ ≤ Real.sqrt (256 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
      _ = Real.sqrt (16 ^ 2 * (N : ℝ)) := by norm_num
      _ = 16 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h12 : (p : ℝ) ^ (6 * ε) * (p : ℝ) ^ (6 * ε) = (p : ℝ) ^ (12 * ε) := by
    rw [← Real.rpow_add hp_pos]; congr 1; ring
  have hpref : (3 + 2 * Real.log (p : ℝ)) *
        (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ))) *
        (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ))) =
      (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (1 + Real.log (p : ℝ)) ^ 2 := by
    calc _ = (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * ((p : ℝ) ^ (6 * ε) * (p : ℝ) ^ (6 * ε)) *
          (1 + Real.log (p : ℝ)) ^ 2 := by ring
      _ = _ := by rw [h12]
  have hinner_bd : 2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
        2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
      4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
        4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by
    have ht1 : 2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) ≤ 4096 * Real.sqrt (M : ℝ) * (N : ℝ) := by
      have hm1 := mul_le_mul hsqI hJ_card (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have ht2 : 2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
        4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by
      have hm1 := mul_le_mul hI_card hsqJ (Real.sqrt_nonneg _) (by positivity)
      have hm2 : 2 * ((I.card : ℝ) * Real.sqrt (J.card : ℝ)) ≤ 4096 * ((M : ℝ) * Real.sqrt (N : ℝ)) := by
        linarith
      have hm3 := mul_le_mul_of_nonneg_right hm2
        (show 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) by positivity)
      calc 2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))
          = (2 * ((I.card : ℝ) * Real.sqrt (J.card : ℝ))) *
              ((p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by ring
        _ ≤ (4096 * ((M : ℝ) * Real.sqrt (N : ℝ))) *
              ((p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := hm3
        _ = 4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
              Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by ring
    linarith
  refine le_trans hhyp ?_
  rw [hpref]
  exact mul_le_mul_of_nonneg_left hinner_bd (by positivity)

end KmsFkm.Medium
