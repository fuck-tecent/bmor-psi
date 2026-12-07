import Mathlib

private lemma ehs_of_ge_two (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1 := by
  set p := (m.factorial + 1).minFac
  have hne : m.factorial + 1 ≠ 1 := by
    have hf : 1 ≤ m.factorial := Nat.factorial_pos m
    omega
  have hp : p.Prime := Nat.minFac_prime hne
  have hpdvd : p ∣ m.factorial + 1 := Nat.minFac_dvd _
  have hmp : m < p := by
    by_contra hle
    have hle' : p ≤ m := Nat.not_lt.mp hle
    have hd1 : p ∣ m.factorial := Nat.dvd_factorial hp.pos hle'
    have hd2 : p ∣ 1 := (Nat.dvd_add_right hd1).mp hpdvd
    exact hp.not_dvd_one hd2
  refine ⟨by omega, p, hp, ?_, hpdvd⟩
  intro hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hmp] at hmod
  omega

theorem Conjectures.Erdos.P1074 : ((
letI := Classical.propDecidable;
let EHS (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1;
Filter.Tendsto (fun x : ℕ => (((Finset.Icc 1 x).filter (fun m => EHS m)).card : ℝ) / (x : ℝ))
  Filter.atTop (nhds 1)
)) := by
  have hcard : ∀ (x : ℕ) (dec : DecidablePred (fun m : ℕ =>
      1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1)),
      1 ≤ x → x - 1 ≤ (@Finset.filter ℕ _ dec (Finset.Icc 1 x)).card := by
    intro x dec hx
    have hsub : Finset.Icc 2 x ⊆ @Finset.filter ℕ _ dec (Finset.Icc 1 x) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm.2⟩, ehs_of_ge_two m hm.1⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  have hcard_le : ∀ (x : ℕ) (dec : DecidablePred (fun m : ℕ =>
      1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1)),
      (@Finset.filter ℕ _ dec (Finset.Icc 1 x)).card ≤ x := by
    intro x dec
    calc (@Finset.filter ℕ _ dec (Finset.Icc 1 x)).card
        ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
      _ = x := by rw [Nat.card_Icc]; omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x : ℕ => ((x : ℝ) - 1) / (x : ℝ))
    (h := fun _ : ℕ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Filter.Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun x : ℕ => (1 : ℝ) - 1 / (x : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx0 : (x : ℝ) ≠ 0 := by positivity
    field_simp
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have h1 := hcard x (fun _ => Classical.propDecidable _) hx
    have hcast : (x : ℝ) - 1 ≤ ((@Finset.filter ℕ
        (fun m => 1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 x)).card : ℝ) := by
      have : ((x - 1 : ℕ) : ℝ) ≤ ((@Finset.filter ℕ
          (fun m => 1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1)
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 x)).card : ℝ) := by
        exact_mod_cast h1
      rwa [Nat.cast_sub hx, Nat.cast_one] at this
    exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg x)
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have h2 : ((@Finset.filter ℕ
        (fun m => 1 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬ Nat.ModEq p 1 m ∧ p ∣ m.factorial + 1)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 x)).card : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast hcard_le x (fun _ => Classical.propDecidable _)
    have hx0 : (0 : ℝ) < x := by positivity
    exact (div_le_one hx0).mpr h2
