import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Band

namespace KcT111

open Finset

noncomputable def ct_twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1

theorem ct_twin_unit (n : ℕ) : 0 ≤ ct_twin n ∧ ct_twin n ≤ 1 := by
  unfold ct_twin
  split_ifs with h
  · have hh : 2 < (n:ℝ) := by exact_mod_cast h.2
    constructor
    · have hpos : 0 < ((n:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
      have hle : 1 / ((n:ℝ)-1)^2 ≤ 1 := (div_le_iff₀ hpos).mpr (by nlinarith)
      linarith
    · have := sq_nonneg ((n:ℝ)-1)
      linarith [one_div_nonneg.mpr this]
  · norm_num

theorem ct_range_lower (k : ℕ) :
    ((k:ℝ)+2)/(2*((k:ℝ)+1)) ≤ ∏ n ∈ range (k+3), ct_twin n := by
  induction k with
  | zero => norm_num [Finset.prod_range_succ, ct_twin]
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, prod_range_succ]
    have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    let a : ℝ := (k:ℝ)+2
    have ap : 0 < a := by dsimp [a]; linarith
    have lo : 1-1/a^2 ≤ ct_twin (k+3) := by
      unfold ct_twin
      split_ifs
      · push_cast
        have eqn : (k:ℝ)+3-1 = a := by dsimp [a]; ring
        rw [eqn]
      · linarith [one_div_nonneg.mpr (sq_nonneg a)]
    have first : 0 ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by positivity
    have factor : 0 ≤ 1-1/a^2 := by
      have h1 : 1 ≤ a^2 := by dsimp [a]; nlinarith [sq_nonneg (k:ℝ)]
      linarith [(div_le_iff₀ (sq_pos_of_pos ap)).mpr (by linarith : (1:ℝ) ≤ 1*a^2)]
    calc
      _ = (((k:ℝ)+2)/(2*((k:ℝ)+1))) * (1-1/a^2) := by
        dsimp [a]
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih lo factor (first.trans ih)

theorem ct_twin_convergence :
    Multipliable ct_twin ∧ (1/2:ℝ) ≤ ∏' n, ct_twin n := by
  let F := fun (s : Finset ℕ) => ∏ i ∈ s, ct_twin i
  have anti : Antitone F := Finset.prod_anti_set_of_le_one₀
    (fun n => (ct_twin_unit n).1) (fun n => (ct_twin_unit n).2)
  have lower (s : Finset ℕ) : (1/2:ℝ) ≤ F s := by
    let k := s.sup id
    have inc : s ⊆ range (k+3) := by
      intro n hn
      have hk : n ≤ k := Finset.le_sup (f := id) hn
      exact mem_range.mpr (by omega)
    have hfrac : (1/2:ℝ) ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hfrac.trans ((ct_range_lower k).trans (anti inc))
  have bd : BddBelow (Set.range F) := ⟨1/2,fun _ ⟨s,hs⟩ => hs ▸ lower s⟩
  have hprod : HasProd ct_twin (⨅ s, F s) := tendsto_atTop_ciInf anti bd
  exact ⟨hprod.multipliable, hprod.tprod_eq ▸ le_ciInf lower⟩

theorem ct_pi_injective {k : ℕ} (Pf : Fin k → Finset ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j)) (f : Fin k → ℕ)
    (hf : ∀ i, f i ∈ Pf i) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have h1 := hf i
  have h2 := hf j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2

theorem ct_primeFactors_prod_fin {k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hp : ∀ i, (f i).Prime) : (∏ i, f i).primeFactors = Finset.univ.image f := by
  have h1 : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [h1, Nat.primeFactors_prod]
  intro p hpm
  rw [Finset.mem_image] at hpm
  obtain ⟨i, -, rfl⟩ := hpm
  exact hp i

theorem Sa_ge_one (N : ℤ) (a : ℕ) : (1 : ℝ) ≤ KcShiftP71.Sa N a := by
  unfold KcShiftP71.Sa KcShiftP71.Ser
  have hT := ct_twin_convergence.2
  unfold ct_twin at hT
  have hpf_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ∏ p ∈ n.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro n
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hh : 2 < (p : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]
      linarith
    · exact le_rfl
  have hS1 : (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have hm := mul_le_mul hT (hpf_ge1 N.natAbs) (by norm_num) (by linarith)
    linarith
  have ha1 := hpf_ge1 a
  nlinarith

theorem card_lower {k : ℕ} (hk : 1 ≤ k) {B θ : ℝ} (hB : 2 ≤ B) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ K x₀ : ℝ, 0 < K ∧ 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 →
      (N.natAbs : ℝ) ≤ x ^ θ → ∀ T : Finset ℕ,
      (∀ a : ℕ, a ∈ T ↔
        ((a ∈ Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1) ∧
            mult k B x a) ∧ Nat.Coprime a N.natAbs)) →
      (Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3) ≤
        K * (Real.log (Real.log x)) ^ k * (T.card : ℝ) := by
  classical
  obtain ⟨T₀, hT₀, hband⟩ := band_lower_excl
  have hBpos : 0 < B := by linarith
  have hKpos : 0 < ∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B) :=
    Finset.prod_pos fun i _ => by positivity
  refine ⟨∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B), max (Real.exp 4) (Real.exp T₀), hKpos, ?_, ?_⟩
  · have h1 : (3 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    exact h1.trans (le_max_left _ _)
  intro x hx N hN hNx T hT
  set L := Real.log x with hLdef
  set M := N.natAbs with hMdef
  have hM0 : 0 < M := Int.natAbs_pos.mpr hN
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_max_left _ _) hx
  have hxeT : Real.exp T₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hLT : T₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hxeT
  have hL4 : 4 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hxe4
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogM : Real.log (M : ℝ) ≤ L := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
    have h1 : Real.log (M : ℝ) ≤ Real.log (x ^ θ) := Real.log_le_log hMpos hNx
    rw [Real.log_rpow hx0] at h1
    have h2 : θ * L ≤ L := by nlinarith
    linarith
  let Pi : Fin k → Finset ℕ := fun i =>
    (Finset.Icc 1 (Nat.ceil (L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)))).filter
      (fun p : ℕ => Nat.Prime p ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
        (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ∧ ¬ (p ∣ M))
  have hmemPi : ∀ (i : Fin k) (p : ℕ), p ∈ Pi i ↔ Nat.Prime p ∧
      L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧ (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ∧
        ¬ (p ∣ M) := by
    intro i p
    simp only [Pi, mem_filter, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      exact ⟨⟨h.1.one_le, Nat.cast_le.mp (h.2.2.1.trans (Nat.le_ceil _))⟩, h⟩
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pi i) (Pi j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemPi i p).mp hpi
    have hj := (hmemPi j p).mp hpj
    have hgap : ∀ a b : ℕ, a < b → 2 * (7 : ℝ) ^ a * B ≤ (7 : ℝ) ^ b * B := by
      intro a b hab
      have hp : (7 : ℝ) ^ (a + 1) ≤ (7 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
      rw [pow_succ] at hp
      have : (0 : ℝ) < (7 : ℝ) ^ a := by positivity
      nlinarith
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hi.2.2.1, hj.2.1]
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hj.2.2.1, hi.2.1]
  have hsub : (Fintype.piFinset Pi).image (fun f => ∏ i : Fin k, f i) ⊆ T := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    have hfi := fun i => (hmemPi i (f i)).mp (Fintype.mem_piFinset.mp hf i)
    rw [hT]
    refine ⟨⟨?_, f, fun i => (hfi i).1, fun i => ⟨(hfi i).2.1, (hfi i).2.2.1⟩, rfl⟩, ?_⟩
    · rw [mem_range]
      apply Nat.lt_succ_of_le
      have hb : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((f i : ℕ) : ℝ) ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
              Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfi i).2.2.1)
          _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
          _ = L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
                ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
              ring
      exact_mod_cast hb.trans (Nat.le_ceil _)
    · apply Nat.Coprime.prod_left
      intro i _
      exact (Nat.Prime.coprime_iff_not_dvd (hfi i).1).mpr (hfi i).2.2.2
  have hprodinj : Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i)
      (Fintype.piFinset Pi : Set (Fin k → ℕ)) := by
    intro f hf f' hf' heq
    have hmemf : ∀ i, f i ∈ Pi i := Fintype.mem_piFinset.mp hf
    have hmemf' : ∀ i, f' i ∈ Pi i := Fintype.mem_piFinset.mp hf'
    have hinj := ct_pi_injective Pi hdisj f hmemf
    have hinj' := ct_pi_injective Pi hdisj f' hmemf'
    have hpf := ct_primeFactors_prod_fin f hinj (fun i => ((hmemPi i (f i)).mp (hmemf i)).1)
    have hpf' := ct_primeFactors_prod_fin f' hinj' (fun i => ((hmemPi i (f' i)).mp (hmemf' i)).1)
    dsimp only at heq
    have himg : Finset.univ.image f = Finset.univ.image f' := by rw [← hpf, ← hpf', heq]
    funext i
    have hmi : f i ∈ Finset.univ.image f' := by
      rw [← himg]; exact mem_image_of_mem f (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.mp hmi
    by_cases hij : i = j
    · subst hij; exact hj.symm
    · exfalso
      have h1 := hmemf i
      have h2 := hmemf' j
      rw [hj] at h2
      exact Finset.disjoint_left.mp (hdisj i j hij) h1 h2
  have hcard_ge : (∏ i : Fin k, ((Pi i).card : ℝ)) ≤ (T.card : ℝ) := by
    have hnat : ∏ i : Fin k, (Pi i).card ≤ T.card := by
      calc ∏ i : Fin k, (Pi i).card = (Fintype.piFinset Pi).card := (Fintype.card_piFinset Pi).symm
        _ = ((Fintype.piFinset Pi).image (fun f => ∏ i : Fin k, f i)).card :=
            (Finset.card_image_of_injOn hprodinj).symm
        _ ≤ T.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  have hband_i : ∀ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤
      (8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) := by
    intro i
    set y := L ^ ((7 : ℝ) ^ (i : ℕ) * B) with hydef
    have hexp_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * B := by
      have : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith
    have hLy : L ≤ y := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge1
    have hyT : T₀ ≤ y := by linarith
    have hy2 : y ^ 2 = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [hydef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    have hb := hband y hyT M hM0 (hlogM.trans hLy) (Pi i) (by
      intro p
      rw [hmemPi i p, hy2])
    rw [hy2] at hb
    have hlog_eq : Real.log (L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) =
        2 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L := Real.log_rpow hL0 _
    rw [hlog_eq] at hb
    have hEq : 4 * (2 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) =
        (8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) := by ring
    linarith
  have hprod_lo : L ^ (((7 : ℝ) ^ k - 1) * B / 3) ≤
      ∏ i : Fin k, ((8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ)) := by
    have hlhs : L ^ (((7 : ℝ) ^ k - 1) * B / 3) =
        ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [← Real.rpow_sum_of_pos hL0]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
        ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
      ring
    rw [hlhs]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg hL0.le _) (fun i _ => hband_i i)
  have hprod_rw : ∏ i : Fin k, ((8 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ)) =
      (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k *
        (∏ i : Fin k, ((Pi i).card : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hpref_nn : 0 ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k := by
    positivity
  calc L ^ (((7 : ℝ) ^ k - 1) * B / 3)
      ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k *
          (∏ i : Fin k, ((Pi i).card : ℝ)) := by rwa [← hprod_rw]
    _ ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_ge hpref_nn

end KcT111
