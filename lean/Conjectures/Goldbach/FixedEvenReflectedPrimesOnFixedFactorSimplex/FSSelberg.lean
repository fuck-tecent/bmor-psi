import Mathlib
/- Extracted from Conjectures.Goldbach.ChenG3SwitchedUpper, lines 4225 to 5998. -/
namespace ChenG3SwitchedUpper

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

noncomputable section

/-! ### Part A: Twin-prime constant and Selberg denominator lower bound -/

lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (A : Finset α) (g : α → β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ A.image g, f b ≤ ∑ a ∈ A, f (g a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.image_insert, Finset.sum_insert has]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

lemma prod_one_le_real {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 1 ≤ f a) :
    1 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma prod_le_one_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    ∏ a ∈ s, f a ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
    have hs1 : ∏ x ∈ s, f x ≤ 1 := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
    have hsg : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
         (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

def c2Factor (p : Nat.Primes) : ℝ :=
  if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1

lemma c2Factor_le_one (p : Nat.Primes) : c2Factor p ≤ 1 := by
  unfold c2Factor
  split_ifs
  · have : (0 : ℝ) ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

lemma c2Factor_pos (p : Nat.Primes) : 0 < c2Factor p := by
  unfold c2Factor
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
    have hsq : (4 : ℝ) ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
    have hinv : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma c2Factor_multipliable : Multipliable c2Factor := by
  let g (p : Nat.Primes) : ℝ := c2Factor p - 1
  have hsum_nat : Summable (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4).congr
      (fun n => by ring)
  have hsum_pr : Summable (fun p : Nat.Primes => (4 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
    hsum_nat.comp_injective Subtype.coe_injective
  have hg : Summable g := hsum_pr.of_norm_bounded (fun p => by
    change |c2Factor p - 1| ≤ 4 / ((p : ℕ) : ℝ) ^ 2
    unfold c2Factor
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
      have h1 : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
      have hsub : (1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 - 1 =
          -(1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by ring
      rw [hsub, abs_neg, abs_of_nonneg h1]
      have hsq : ((p : ℕ) : ℝ) ^ 2 / 4 ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    · simp only [sub_self, abs_zero]
      positivity)
  exact (Real.multipliable_one_add_of_summable hg).congr (fun p => by dsimp [g]; ring)

private lemma prod_one_sub_inv_sq (M : ℕ) (hM : 2 ≤ M) :
    ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    norm_num [Finset.Icc_self]
  | succ m hm ih =>
    have hcons : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotin : m + 1 ∉ Finset.Icc 2 m := by simp [Finset.mem_Icc]
    rw [hcons, Finset.prod_insert hnotin, ih]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hms : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm0, hms]
    ring

lemma c2_pos :
    0 < ∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 1 := by
  have hhas : HasProd c2Factor (∏' p : Nat.Primes, c2Factor p) := c2Factor_multipliable.hasProd
  have hge : (1 / 2 : ℝ) ≤ ∏' p : Nat.Primes, c2Factor p := by
    apply ge_of_tendsto hhas
    filter_upwards with S
    let fsup : Nat.Primes → ℕ := fun p => (p : ℕ) - 1
    let M : ℕ := max 2 (S.sup fsup)
    have hM2 : 2 ≤ M := le_max_left _ _
    let S3 : Finset Nat.Primes := S.filter (fun p : Nat.Primes => 2 < (p : ℕ))
    have hS_eq : ∏ p ∈ S, c2Factor p = ∏ p ∈ S3, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun p : Nat.Primes => 2 < (p : ℕ))]
      have h1 : ∏ p ∈ S.filter (fun p : Nat.Primes => ¬ 2 < (p : ℕ)), c2Factor p = 1 :=
        Finset.prod_eq_one (fun p hp => by
          have hp' : ¬ 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
          simp [c2Factor, hp'])
      rw [h1, mul_one]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      simp [c2Factor, hp']
    rw [hS_eq]
    have hinj : Set.InjOn fsup (S3 : Set Nat.Primes) := by
      intro p hp q hq hpq
      have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      have hq2 : 2 < (q : ℕ) := (Finset.mem_filter.mp hq).2
      have hsub : (p : ℕ) - 1 = (q : ℕ) - 1 := hpq
      exact Subtype.ext (by omega)
    have himg : S3.image fsup ⊆ Finset.Icc 2 M := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      have hle1 : fsup p ≤ S.sup fsup := Finset.le_sup hpS
      have hle : fsup p ≤ M := hle1.trans (le_max_right _ _)
      have hge2 : 2 ≤ fsup p := by dsimp [fsup]; omega
      exact Finset.mem_Icc.mpr ⟨hge2, hle⟩
    have hprod_eq : ∏ p ∈ S3, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) =
        ∏ k ∈ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) := by
      rw [Finset.prod_image hinj]
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
      dsimp [fsup]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hprod_eq]
    have hsub : ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) ≤
        ∏ k ∈ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) := by
      rw [← Finset.prod_sdiff himg]
      have hle1 : ∏ k ∈ Finset.Icc 2 M \ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 := by
        apply prod_le_one_real
        · intro k hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
          have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
          linarith
        · intro k _
          have : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
          linarith
      have hpos_img : 0 ≤ ∏ k ∈ S3.image fsup, (1 - 1 / (k : ℝ) ^ 2) := by
        apply Finset.prod_nonneg
        intro k hk
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp (himg hk)).1
        have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      nlinarith
    have hval := prod_one_sub_inv_sq M hM2
    have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
      have hMp : (0 : ℝ) < M := by positivity
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact hhalf.trans (hval ▸ hsub)
  have hC2_eq : (∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, c2Factor p := rfl
  linarith

lemma exists_cutoff_c2_approx {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Y : ℕ, 2 ≤ Y ∧
      (1 - δ) / (∏' p : Nat.Primes, c2Factor p) ≤
        ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
  set C2 := ∏' p : Nat.Primes, c2Factor p
  have hC2 : 0 < C2 := c2_pos
  have hlt : C2 < C2 / (1 - δ) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hhas : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, c2Factor p) atTop (𝓝 C2) :=
    c2Factor_multipliable.hasProd
  obtain ⟨S₀, hS₀⟩ := (Filter.eventually_atTop.mp (hhas (Iio_mem_nhds hlt)))
  let fval : Nat.Primes → ℕ := fun p => (p : ℕ)
  let Y : ℕ := max 2 (S₀.sup fval)
  refine ⟨Y, le_max_left _ _, ?_⟩
  let gemb : {p : ℕ // p ∈ (Finset.Icc 3 Y).filter Nat.Prime} ↪ Nat.Primes :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : a = b := congrArg (fun p : Nat.Primes => (p : ℕ)) hab
      subst hab'
      rfl⟩
  let S_Y : Finset Nat.Primes := ((Finset.Icc 3 Y).filter Nat.Prime).attach.map gemb
  have hS_sub : S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)) ⊆ S_Y := by
    intro p hp
    have hpS : p ∈ S₀ := (Finset.mem_filter.mp hp).1
    have hp2 : 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
    have hsup : fval p ≤ S₀.sup fval := Finset.le_sup hpS
    have hpY : (p : ℕ) ≤ Y := hsup.trans (le_max_right _ _)
    have hmem : (p : ℕ) ∈ (Finset.Icc 3 Y).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpY⟩, p.2⟩
    exact Finset.mem_map.mpr ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hprod_SY : ∏ p ∈ S_Y, c2Factor p ≤ ∏ p ∈ S₀, c2Factor p := by
    have h1 : ∏ p ∈ S₀, c2Factor p =
        ∏ p ∈ S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)), c2Factor p := by
      rw [← Finset.prod_filter_mul_prod_filter_not S₀ (fun p : Nat.Primes => 2 < (p : ℕ))]
      have htriv : ∏ p ∈ S₀.filter (fun p : Nat.Primes => ¬ 2 < (p : ℕ)), c2Factor p = 1 :=
        Finset.prod_eq_one (fun p hp => by
          have hp' : ¬ 2 < (p : ℕ) := (Finset.mem_filter.mp hp).2
          simp [c2Factor, hp'])
      rw [htriv, mul_one]
    rw [h1, ← Finset.prod_sdiff hS_sub]
    have hle1 : ∏ p ∈ S_Y \ S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)), c2Factor p ≤ 1 :=
      prod_le_one_real _ _ (fun p _ => (c2Factor_pos p).le) (fun p _ => c2Factor_le_one p)
    have hpos : 0 ≤ ∏ p ∈ S₀.filter (fun p : Nat.Primes => 2 < (p : ℕ)), c2Factor p :=
      Finset.prod_nonneg (fun p _ => (c2Factor_pos p).le)
    nlinarith
  have hSY_val : ∏ p ∈ S_Y, c2Factor p =
      ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    dsimp [S_Y]
    rw [Finset.prod_map]
    conv_rhs => rw [← Finset.prod_attach ((Finset.Icc 3 Y).filter Nat.Prime)]
    apply Finset.prod_congr rfl
    rintro ⟨p, hp⟩ _
    have hp2 : 2 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    change c2Factor ⟨p, (Finset.mem_filter.mp hp).2⟩ = 1 - 1 / ((p : ℝ) - 1) ^ 2
    simp [c2Factor, hp2]
  have hle : ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ C2 / (1 - δ) := by
    rw [← hSY_val]
    exact hprod_SY.trans (hS₀ S₀ le_rfl).le
  have hpos_prod : 0 < ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hle' : (1 - δ) * ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ C2 := by
    rw [le_div_iff₀ (by linarith)] at hle
    linarith
  rw [Finset.prod_inv_distrib, div_le_iff₀ hC2]
  calc 1 - δ
      = (1 - δ) * 1 := (mul_one _).symm
    _ = (1 - δ) * ((∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))⁻¹) := by
        rw [mul_inv_cancel₀ hpos_prod.ne']
    _ = (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))⁻¹ *
          ((1 - δ) * ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by ring
    _ ≤ (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))⁻¹ * C2 := by
        gcongr

/-! ### Sieve weight psiSieve and Dset -/

def psiSieve (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)

def Dset (N R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ Nat.Coprime d N)

def selbergG (N R : ℕ) : ℝ :=
  ∑ m ∈ Dset N R, (psiSieve m)⁻¹

lemma mem_Dset_iff {N R d : ℕ} :
    d ∈ Dset N R ↔ 1 ≤ d ∧ d ≤ R ∧ Squarefree d ∧ Nat.Coprime d N := by
  simp [Dset, Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma one_mem_Dset {N R : ℕ} (hR : 1 ≤ R) : 1 ∈ Dset N R :=
  mem_Dset_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left N⟩

lemma dvd_mem_Dset {N R m d : ℕ} (hm : m ∈ Dset N R) (hd : d ∣ m) : d ∈ Dset N R := by
  obtain ⟨hm1, hmR, hmsq, hmcop⟩ := mem_Dset_iff.mp hm
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm1
  have hdR : d ≤ R := (Nat.le_of_dvd hm1 hd).trans hmR
  exact mem_Dset_iff.mpr ⟨hd0, hdR, hmsq.squarefree_of_dvd hd, hmcop.coprime_dvd_left hd⟩

lemma odd_prime_of_coprime_even {N d p : ℕ} (hN : Even N) (hcop : Nat.Coprime d N)
    (hp : p ∈ d.primeFactors) : 2 < p := by
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
    have : 2 ∣ Nat.gcd d N := Nat.dvd_gcd hp_dvd h2N
    rw [hcop] at this
    omega
  have := hp_pr.two_le
  omega

lemma psiSieve_pos {N m : ℕ} (hN : Even N) (hcop : Nat.Coprime m N) : 0 < psiSieve m := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 < p := odd_prime_of_coprime_even hN hcop hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  linarith

lemma one_le_psiSieve {N m : ℕ} (hN : Even N) (hcop : Nat.Coprime m N) : 1 ≤ psiSieve m := by
  apply prod_one_le_real
  intro p hp
  have hp2 : 2 < p := odd_prime_of_coprime_even hN hcop hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  linarith

lemma psiSieve_one : psiSieve 1 = 1 := by
  simp [psiSieve]

lemma psiSieve_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    psiSieve (a * b) = psiSieve a * psiSieve b := by
  unfold psiSieve
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma totient_eq_prod_sub_one_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_eq_mul_prod_factors d
  have h2 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hd0
  have hfact : ∀ p ∈ d.primeFactors, d.factorization p = 1 := fun p hp => by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < d.factorization p := (hp_pr.dvd_iff_one_le_factorization hd0).mp hp_dvd
    have hle : d.factorization p ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ d.factorization p := by omega
      have hsq : p * p ∣ d := by
        rw [← sq]
        exact (pow_dvd_pow p h2le).trans (Nat.ordProj_dvd d p)
      exact hp_pr.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    omega
  have hprod_p : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [h2]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hfact p hp, pow_one]
  have hq := congrArg (fun x : ℚ => (x : ℝ)) h1
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at hq
  rw [hq, hprod_p, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hp0]

lemma psiSieve_le_totient {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    psiSieve d ≤ (d.totient : ℝ) := by
  unfold psiSieve
  rw [totient_eq_prod_sub_one_of_squarefree hd hd0]
  apply prod_le_prod_nonneg
  · intro p hp
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  · intro p _
    linarith

lemma one_le_selbergG {N R : ℕ} (hR : 1 ≤ R) : 1 ≤ selbergG N R := by
  unfold selbergG
  have h1 : 1 ∈ Dset N R := one_mem_Dset hR
  calc (1 : ℝ) = (psiSieve 1)⁻¹ := by simp [psiSieve_one]
    _ ≤ ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
      apply Finset.single_le_sum (f := fun m => (psiSieve m)⁻¹) _ h1
      intro m _
      have : 0 ≤ psiSieve m := Finset.prod_nonneg (fun p hp => by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith)
      positivity

lemma primeFactors_subset_sum_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M : ℕ) :
    (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ S), (x : ℝ)⁻¹) ≤
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ ∅) ⊆ {1} := by
      intro x hx
      obtain ⟨hxI, hpf⟩ := Finset.mem_filter.mp hx
      have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hxI).1; omega
      have hpf_empty : x.primeFactors = ∅ := Finset.subset_empty.mp hpf
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne1
      have : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hx0⟩
      rw [hpf_empty] at this
      exact Finset.notMem_empty _ this
    calc (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ ∅), (x : ℝ)⁻¹)
        ≤ ∑ x ∈ ({1} : Finset ℕ), (x : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let K := Nat.log 2 M
    let A := (Finset.range (K + 1)).product ((Finset.Icc 1 M).filter (fun y => y.primeFactors ⊆ S))
    have hcover : (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ insert p S) ⊆
        A.image (fun ky => p ^ ky.1 * ky.2) := by
      intro x hx
      obtain ⟨hxI, hpf⟩ := Finset.mem_filter.mp hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hxI).1
      have hxM : x ≤ M := (Finset.mem_Icc.mp hxI).2
      let k := x.factorization p
      let y := x / p ^ k
      have hk_le : k ≤ K := by
        apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
          _ ≤ x := Nat.le_of_dvd hx1 (Nat.ordProj_dvd x p)
          _ ≤ M := hxM
      have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
      have hxy : p ^ k * y = x := Nat.mul_div_cancel' hpk_dvd
      have hy_pos : 1 ≤ y := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hxy
        omega)
      have hy_le : y ≤ M := (Nat.div_le_self x (p ^ k)).trans hxM
      have hyp : ¬ p ∣ y := Nat.not_dvd_ordCompl hp_pr (by omega)
      have hy_pf : y.primeFactors ⊆ S := by
        intro q hq
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hq_dvd : q ∣ y := Nat.dvd_of_mem_primeFactors hq
        have hq_x : q ∈ x.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd.trans (Nat.div_dvd_of_dvd hpk_dvd), by omega⟩
        rcases Finset.mem_insert.mp (hpf hq_x) with rfl | hqS
        · exact (hyp hq_dvd).elim
        · exact hqS
      refine Finset.mem_image.mpr ⟨(k, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_pos, hy_le⟩, hy_pf⟩⟩, hxy⟩
    have hsum_le : (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ insert p S), (x : ℝ)⁻¹) ≤
        ∑ ky ∈ A, ((p ^ ky.1 * ky.2 : ℕ) : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)).trans
        (sum_image_le_of_nonneg A (fun ky => p ^ ky.1 * ky.2) (fun x : ℕ => (x : ℝ)⁻¹)
          (fun _ => by positivity))
    have hA_eq : (∑ ky ∈ A, ((p ^ ky.1 * ky.2 : ℕ) : ℝ)⁻¹) =
        (∑ k ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ k) *
          ∑ y ∈ (Finset.Icc 1 M).filter (fun y => y.primeFactors ⊆ S), (y : ℝ)⁻¹ := by
      dsimp [A]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      push_cast
      rw [mul_inv, inv_pow]
    have hpR : 1 < (p : ℝ) := by exact_mod_cast hp_pr.one_lt
    have hgeom : (∑ k ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ k) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hne : ((p : ℝ)⁻¹) ≠ 1 := (inv_lt_one_of_one_lt₀ hpR).ne
      rw [geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)
      have hnum : 1 - ((p : ℝ)⁻¹) ^ (K + 1) ≤ 1 := by
        have : 0 ≤ ((p : ℝ)⁻¹) ^ (K + 1) := by positivity
        linarith
      calc (1 - ((p : ℝ)⁻¹) ^ (K + 1)) / (1 - (p : ℝ)⁻¹)
          ≤ 1 / (1 - (p : ℝ)⁻¹) := div_le_div_of_nonneg_right hnum hpos.le
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          field_simp [hp0, (by linarith : (p : ℝ) - 1 ≠ 0)]
    have hih := ih hS' M
    calc (∑ x ∈ (Finset.Icc 1 M).filter (fun x => x.primeFactors ⊆ insert p S), (x : ℝ)⁻¹)
        ≤ _ := hsum_le
      _ = _ := hA_eq
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) :=
        mul_le_mul hgeom hih (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)

lemma totient_div_self_eq_prod (d : ℕ) (hd : d ≠ 0) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h1 := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at h1
  have htot0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hprod0 : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    intro heq
    have : (1 : ℝ) = (p : ℝ)⁻¹ := by linarith
    have : (p : ℝ) = 1 := by
      have := congrArg Inv.inv this
      simpa using this.symm
    linarith
  have hrec : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp [hp0, (by linarith : (p : ℝ) - 1 ≠ 0)]
  rw [← hrec, h1]
  field_simp [hd0, hprod0]

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact squarefree_one
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq)))
    rw [Finset.prod_insert hpS]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hS'⟩

lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hne : ∏ q ∈ S, q ≠ 0 := (Finset.prod_pos (fun q hq => (hS' q hq).pos)).ne'
    rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors, ih hS',
      Finset.singleton_union]

private lemma gcd_mul_coprime_cancel {a b P : ℕ} (ha : a ∣ P) (hb : Nat.Coprime b P) :
    Nat.gcd (a * b) P = a := by
  apply Nat.dvd_antisymm
  · exact (hb.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * b) P)).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left (a * b) P)
  · exact Nat.dvd_gcd (dvd_mul_right a b) ha

private lemma prod_dvd_of_nat_coprime {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) : (∏ a ∈ s, f a) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop_a : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun hab => has (hab ▸ hb)))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy) (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

private lemma sum_inv_psiSieve_divisors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∑ d₁ ∈ (∏ p ∈ S, p).divisors, (psiSieve d₁)⁻¹ =
      ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hP_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS_pr p hp).pos)
  have hP_sq : Squarefree (∏ p ∈ S, p) := squarefree_prod_primes S hS_pr
  have hP_pf : (∏ p ∈ S, p).primeFactors = S := primeFactors_prod_primes S hS_pr
  have hbij : ∑ d₁ ∈ (∏ p ∈ S, p).divisors, (psiSieve d₁)⁻¹ =
      ∑ T ∈ S.powerset, ∏ p ∈ T, ((p : ℝ) - 2)⁻¹ := by
    refine Finset.sum_bij (fun d₁ _ => d₁.primeFactors) ?_ ?_ ?_ ?_
    · intro d₁ hd₁
      rw [Finset.mem_powerset, ← hP_pf]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd₁) hP_pos.ne'
    · intro a ha b hb hab
      have ha_sq := hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
      have hb_sq := hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
      rw [← Nat.prod_primeFactors_of_squarefree ha_sq,
          ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
    · intro T hT
      have hT' : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hS_pr p (hT' hp)
      exact ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ id hT', hP_pos.ne'⟩,
        primeFactors_prod_primes T hT_pr⟩
    · intro d₁ _
      unfold psiSieve
      rw [Finset.prod_inv_distrib]
  rw [hbij, ← Finset.prod_one_add (f := fun p : ℕ => ((p : ℝ) - 2)⁻¹) S]
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma selbergG_split_D1_D2 {N R Y : ℕ} (hN : Even N)
    (_hR : (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p) ≤ R) :
    (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∑ d₂ ∈ (Finset.Icc 1 (R / (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p))).filter
        (fun d => Squarefree d ∧ Nat.Coprime d (2 * N * (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p))),
        (psiSieve d₂)⁻¹) ≤
      selbergG N R := by
  set S_Y := (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set P_Y := ∏ p ∈ S_Y, p
  set D2 := (Finset.Icc 1 (R / P_Y)).filter (fun d => Squarefree d ∧ Nat.Coprime d (2 * N * P_Y))
  have hS_Y_pr : ∀ p ∈ S_Y, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hS_Y_gt2 : ∀ p ∈ S_Y, p.Prime ∧ 2 < p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hPY_pos : 0 < P_Y := Finset.prod_pos (fun p hp => (hS_Y_pr p hp).pos)
  have hPY_sq : Squarefree P_Y := squarefree_prod_primes S_Y hS_Y_pr
  have hPY_cop : Nat.Coprime P_Y N :=
    Nat.Coprime.prod_left (fun p hp => (hS_Y_pr p hp).coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hp).2.2)
  set D1 : Finset ℕ := P_Y.divisors
  have hD1_prod : ∑ d₁ ∈ D1, (psiSieve d₁)⁻¹ =
      ∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    sum_inv_psiSieve_divisors hS_Y_gt2
  rw [← hD1_prod, Finset.sum_mul_sum, ← Finset.sum_product']
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have hmem : ∀ x ∈ D1 ×ˢ D2, f x ∈ Dset N R := by
    rintro ⟨d₁, d₂⟩ hx
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hx
    have hd₁_dvd : d₁ ∣ P_Y := Nat.dvd_of_mem_divisors hd₁
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
    have hd₁_le : d₁ ≤ P_Y := Nat.le_of_dvd hPY_pos hd₁_dvd
    have hd₂_f := Finset.mem_filter.mp hd₂
    have hd₂_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂_f.1).1
    have hd₂_M : d₂ ≤ R / P_Y := (Finset.mem_Icc.mp hd₂_f.1).2
    have hd₂_copN : Nat.Coprime d₂ N :=
      hd₂_f.2.2.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left N 2) P_Y)
    have hd₂_copPY : Nat.Coprime d₂ P_Y :=
      hd₂_f.2.2.coprime_dvd_right (dvd_mul_left P_Y (2 * N))
    have hcop12 : Nat.Coprime d₁ d₂ := hd₂_copPY.symm.coprime_dvd_left hd₁_dvd
    apply mem_Dset_iff.mpr
    refine ⟨Nat.mul_pos hd₁_pos hd₂_pos, ?_,
      (Nat.squarefree_mul hcop12).mpr ⟨hPY_sq.squarefree_of_dvd hd₁_dvd, hd₂_f.2.1⟩,
      Nat.Coprime.mul_left (hPY_cop.coprime_dvd_left hd₁_dvd) hd₂_copN⟩
    calc d₁ * d₂ ≤ P_Y * (R / P_Y) := Nat.mul_le_mul hd₁_le hd₂_M
      _ ≤ R := Nat.mul_div_le R P_Y
  have himg : (∑ x ∈ D1 ×ˢ D2, (psiSieve (f x))⁻¹) =
      ∑ m ∈ (D1 ×ˢ D2).image f, (psiSieve m)⁻¹ := by
    refine (Finset.sum_image (f := fun m => (psiSieve m)⁻¹) ?_).symm
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    have ha₁_dvd : a₁ ∣ P_Y := Nat.dvd_of_mem_divisors ha₁
    have hb₁_dvd : b₁ ∣ P_Y := Nat.dvd_of_mem_divisors hb₁
    have ha₂_cop : Nat.Coprime a₂ P_Y :=
      ((Finset.mem_filter.mp ha₂).2.2).coprime_dvd_right (dvd_mul_left P_Y (2 * N))
    have hb₂_cop : Nat.Coprime b₂ P_Y :=
      ((Finset.mem_filter.mp hb₂).2.2).coprime_dvd_right (dvd_mul_left P_Y (2 * N))
    have hgcd_a : Nat.gcd (a₁ * a₂) P_Y = a₁ := gcd_mul_coprime_cancel ha₁_dvd ha₂_cop
    have hgcd_b : Nat.gcd (b₁ * b₂) P_Y = b₁ := gcd_mul_coprime_cancel hb₁_dvd hb₂_cop
    have h1 : a₁ = b₁ := by
      calc a₁ = Nat.gcd (a₁ * a₂) P_Y := hgcd_a.symm
        _ = Nat.gcd (b₁ * b₂) P_Y := by rw [show a₁ * a₂ = b₁ * b₂ from hab]
        _ = b₁ := hgcd_b
    have ha₁_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
    have h2 : a₂ = b₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (by simpa [f, h1] using hab)
    exact Prod.ext h1 h2
  calc ∑ x ∈ D1 ×ˢ D2, (psiSieve x.1)⁻¹ * (psiSieve x.2)⁻¹
      = ∑ x ∈ D1 ×ˢ D2, (psiSieve (f x))⁻¹ := by
        apply Finset.sum_congr rfl
        rintro ⟨d₁, d₂⟩ hx
        obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hx
        have hd₁_pos : d₁ ≠ 0 := (Nat.pos_of_mem_divisors hd₁).ne'
        have hd₂_pos : d₂ ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
          omega
        have hd₂_copPY : Nat.Coprime d₂ P_Y :=
          ((Finset.mem_filter.mp hd₂).2.2).coprime_dvd_right (dvd_mul_left P_Y (2 * N))
        have hcop12 : Nat.Coprime d₁ d₂ :=
          hd₂_copPY.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁)
        rw [← mul_inv, psiSieve_mul_of_coprime hd₁_pos hd₂_pos hcop12]
    _ = ∑ m ∈ (D1 ×ˢ D2).image f, (psiSieve m)⁻¹ := himg
    _ ≤ ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
          exact hmem x hx
        · intro m hm _
          exact (inv_pos.mpr (psiSieve_pos hN (mem_Dset_iff.mp hm).2.2.2)).le

private lemma harmonic_le_prod_D2 {N M P_Y : ℕ} (hN : Even N) (hN0 : 0 < N) (hPY : 0 < P_Y) :
    let K := 2 * N * P_Y
    let D2 := (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d K)
    (harmonic M : ℝ) ≤
      (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ := by
  intro K D2
  have hK0 : K ≠ 0 := by positivity
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  let U := (Finset.Icc 1 M).filter (fun u => u.primeFactors ⊆ K.primeFactors)
  let D2_inner (d₂ : ℕ) := (Finset.Icc 1 M).filter (fun w => w.primeFactors ⊆ d₂.primeFactors)
  have hsplit_n : ∀ n ∈ Finset.Icc 1 M, ∃ u ∈ U, ∃ d₂ ∈ D2, ∃ w ∈ D2_inner d₂, n = u * (d₂ * w) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    let v : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ K), p ^ (n.factorization p)
    let u : ℕ := n / v
    have hv_dvd : v ∣ n := by
      apply prod_dvd_of_nat_coprime
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq).pow _ _
      · intro p _
        exact Nat.ordProj_dvd n p
    have huv : u * v = n := Nat.div_mul_cancel hv_dvd
    have hv1 : 1 ≤ v := Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
    have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at huv; omega)
    have huM : u ≤ M := (Nat.div_le_self n v).trans hnM
    have hvM : v ≤ M := (Nat.le_of_dvd hn1 hv_dvd).trans hnM
    have hv_copK : Nat.Coprime v K :=
      Nat.Coprime.prod_left (fun p hp =>
        ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
          (Finset.mem_filter.mp hp).2).pow_left _)
    have hu_pf : u.primeFactors ⊆ K.primeFactors := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_u : p ∣ u := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_n : p ∣ n := hp_dvd_u.trans (Nat.div_dvd_of_dvd hv_dvd)
      have hpk : p ∣ K := by
        by_contra hnot
        have hmem_f : p ∈ n.primeFactors.filter (fun p => ¬ p ∣ K) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_n, by omega⟩, hnot⟩
        have hpow_dvd : p ^ (n.factorization p) ∣ v := Finset.dvd_prod_of_mem _ hmem_f
        have hu_cop : ¬ p ∣ u := by
          have hfact_v : v.factorization p = n.factorization p := by
            have h1 := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hv_dvd p
            have h2 : n.factorization p ≤ v.factorization p :=
              (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
            omega
          have hfact_mul : (u * v).factorization p = u.factorization p + v.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          rw [huv] at hfact_mul
          have : u.factorization p = 0 := by omega
          exact fun h => by
            have := (hp_pr.dvd_iff_one_le_factorization (by omega)).mp h
            omega
        exact hu_cop hp_dvd_u
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpk, hK0⟩
    let d₂ := ∏ p ∈ v.primeFactors, p
    let w := v / d₂
    have hd₂_pr : ∀ p ∈ v.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hd₂_dvd : d₂ ∣ v := by
      apply prod_dvd_of_nat_coprime
      · intro p hp q hq hpq
        exact (Nat.coprime_primes (hd₂_pr p hp) (hd₂_pr q hq)).mpr hpq
      · intro p hp
        exact Nat.dvd_of_mem_primeFactors hp
    have hd₂w : d₂ * w = v := Nat.mul_div_cancel' hd₂_dvd
    have hd₂_pos : 1 ≤ d₂ := Finset.prod_pos (fun p hp => (hd₂_pr p hp).pos)
    have hd₂_le : d₂ ≤ M := (Nat.le_of_dvd hv1 hd₂_dvd).trans hvM
    have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd₂w; omega)
    have hw_le : w ≤ M := (Nat.div_le_self v d₂).trans hvM
    have hd₂_pf : d₂.primeFactors = v.primeFactors := primeFactors_prod_primes _ hd₂_pr
    have hw_pf : w.primeFactors ⊆ d₂.primeFactors := by
      rw [hd₂_pf]
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd₂_dvd) (by omega)
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huM⟩, hu_pf⟩,
      d₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₂_pos, hd₂_le⟩,
        squarefree_prod_primes _ hd₂_pr, hv_copK.coprime_dvd_left hd₂_dvd⟩,
      w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw_pos, hw_le⟩, hw_pf⟩, ?_⟩
    rw [hd₂w, huv]
  let Tset := U.sigma (fun _ => D2.sigma D2_inner)
  let mul3 : (Σ _ : ℕ, Σ d₂ : ℕ, ℕ) → ℕ := fun x => x.1 * (x.2.1 * x.2.2)
  have hcov : Finset.Icc 1 M ⊆ Tset.image mul3 := by
    intro n hn
    obtain ⟨u, hu, d₂, hd₂, w, hw, rfl⟩ := hsplit_n n hn
    exact Finset.mem_image.mpr ⟨⟨u, ⟨d₂, w⟩⟩, Finset.mem_sigma.mpr ⟨hu, Finset.mem_sigma.mpr ⟨hd₂, hw⟩⟩, rfl⟩
  have hsum1 : (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤
      (∑ u ∈ U, (u : ℝ)⁻¹) * ∑ d₂ ∈ D2, (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹ := by
    calc (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹)
        ≤ ∑ n ∈ Tset.image mul3, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ Tset, (mul3 x : ℝ)⁻¹ :=
          sum_image_le_of_nonneg Tset mul3 (fun n : ℕ => (n : ℝ)⁻¹) (fun _ => by positivity)
      _ = (∑ u ∈ U, (u : ℝ)⁻¹) * ∑ d₂ ∈ D2, (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹ := by
          dsimp [Tset, mul3]
          rw [Finset.sum_sigma, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_sigma, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d₂ _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          push_cast
          ring
  have hu_bound : (∑ u ∈ U, (u : ℝ)⁻¹) ≤ ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    primeFactors_subset_sum_inv_le K.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) M
  have hd₂_bound : (∑ d₂ ∈ D2, (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹) ≤
      ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ := by
    apply Finset.sum_le_sum
    intro d₂ hd₂
    have hd₂_f := Finset.mem_filter.mp hd₂
    have hd₂_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂_f.1).1
    have hd₂_sq : Squarefree d₂ := hd₂_f.2.1
    have hw_bound : (∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹) ≤
        ∏ p ∈ d₂.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
      primeFactors_subset_sum_inv_le d₂.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) M
    have htot_eq : (d₂ : ℝ)⁻¹ * ∏ p ∈ d₂.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        (d₂.totient : ℝ)⁻¹ := by
      rw [← totient_div_self_eq_prod d₂ (by omega)]
      have hd₂R : (d₂ : ℝ) ≠ 0 := by positivity
      field_simp [hd₂R]
    have hpsi_le : (d₂.totient : ℝ)⁻¹ ≤ (psiSieve d₂)⁻¹ := by
      have hd₂_copN : Nat.Coprime d₂ N :=
        hd₂_f.2.2.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left N 2) P_Y)
      exact inv_anti₀ (psiSieve_pos hN hd₂_copN) (psiSieve_le_totient hd₂_sq (by omega))
    calc (d₂ : ℝ)⁻¹ * ∑ w ∈ D2_inner d₂, (w : ℝ)⁻¹
        ≤ (d₂ : ℝ)⁻¹ * ∏ p ∈ d₂.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hw_bound (by positivity)
      _ = (d₂.totient : ℝ)⁻¹ := htot_eq
      _ ≤ (psiSieve d₂)⁻¹ := hpsi_le
  exact hsum1.trans (mul_le_mul hu_bound hd₂_bound (Finset.sum_nonneg (fun _ _ => by positivity))
    (Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)))

lemma selbergG_lower_bound {N R Y : ℕ} (hN : Even N) (hN0 : 0 < N)
    (hR : (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p) ≤ R) :
    (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
        Real.log ((R : ℝ) / (∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p : ℕ)) ≤
      selbergG N R := by
  let S_Y := (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  let P_Y := ∏ p ∈ S_Y, p
  have hS_Y_pr : ∀ p ∈ S_Y, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPY_pos : 0 < P_Y := Finset.prod_pos (fun p hp => (hS_Y_pr p hp).pos)
  have hPY_pf : P_Y.primeFactors = S_Y := primeFactors_prod_primes S_Y hS_Y_pr
  let M : ℕ := R / P_Y
  let K : ℕ := 2 * N * P_Y
  let D2 : Finset ℕ := (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d K)
  have hG_ge : (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (∑ d₂ ∈ D2, (psiSieve d₂)⁻¹) ≤
      selbergG N R := selbergG_split_D1_D2 hN hR
  have hharm_le : (harmonic M : ℝ) ≤
      (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ :=
    harmonic_le_prod_D2 hN hN0 hPY_pos
  have hK_pf : K.primeFactors = insert 2 (S_Y ∪ N.primeFactors.filter (2 < ·)) := by
    ext p
    simp only [K, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or, Finset.mem_insert,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp_dvd, _⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right
        have hp_gt2 : 2 < p := by have := hp.two_le; omega
        rcases hp.dvd_mul.mp hp_dvd with h2N | hPY
        · rcases hp.dvd_mul.mp h2N with h2 | hN_dvd
          · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
          · right; exact ⟨⟨hp, hN_dvd, hN0.ne'⟩, hp_gt2⟩
        · left
          have hmem : p ∈ P_Y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hPY, hPY_pos.ne'⟩
          rw [hPY_pf] at hmem
          exact hmem
    · intro hcase
      rcases hcase with hp2 | hSY | ⟨⟨hp, hpN, _⟩, _⟩
      · rw [hp2]
        exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_right 2 N) P_Y,
          ⟨⟨by decide, hN0.ne'⟩, hPY_pos.ne'⟩⟩
      · exact ⟨hS_Y_pr p hSY, (Finset.dvd_prod_of_mem (fun q : ℕ => q) hSY).trans (dvd_mul_left P_Y (2 * N)),
          ⟨⟨by decide, hN0.ne'⟩, hPY_pos.ne'⟩⟩
      · exact ⟨hp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpN 2) P_Y,
          ⟨⟨by decide, hN0.ne'⟩, hPY_pos.ne'⟩⟩
  have h2_notin : 2 ∉ S_Y ∪ N.primeFactors.filter (2 < ·) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, S_Y]
    rintro (⟨⟨h3, _⟩, _⟩ | ⟨_, h2⟩) <;> omega
  have hdisj : Disjoint S_Y (N.primeFactors.filter (2 < ·)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp2).1)
  have hK_prod : ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      (2 : ℝ) * (∏ p ∈ S_Y, ((p : ℝ) / ((p : ℝ) - 1))) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hK_pf, Finset.prod_insert h2_notin, Finset.prod_union hdisj]
    norm_num [mul_assoc]
  have hS_Y_split : ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ =
      (∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        ∏ p ∈ ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N), (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.Icc 3 Y).filter Nat.Prime) (fun p => ¬ p ∣ N)]
    have hS1 : ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => ¬ p ∣ N) = S_Y := by
      ext p; simp [S_Y, Finset.mem_filter, and_comm, and_assoc]
    have hS2 : ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => ¬ ¬ p ∣ N) =
        ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N) := by
      ext p; simp
    rw [hS1, hS2]
  have hS_Y_match : (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∏ p ∈ S_Y, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ =
      ∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    change (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ S_Y, (((p : ℝ) / ((p : ℝ) - 1))⁻¹)) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have h3 : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [h1]; ring
    rw [h3, inv_div, inv_div]
    field_simp [hp0, h1, h2]
  have hN_match : (∏ p ∈ ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
      (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) ≤
      (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    let A_Y := ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N)
    let B_N := N.primeFactors.filter (2 < ·)
    have hsub : A_Y ⊆ B_N := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      have hp3 := (Finset.mem_Icc.mp hp2.1).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp2.2, hp1.2, hN0.ne'⟩, by omega⟩
    have hsplit_num : ∏ p ∈ B_N, (((p : ℝ) - 2) / ((p : ℝ) - 1)) =
        (∏ p ∈ B_N \ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
          ∏ p ∈ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1)) :=
      (Finset.prod_sdiff hsub).symm
    have hsplit_den : ∏ p ∈ B_N, ((p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ B_N \ A_Y, ((p : ℝ) / ((p : ℝ) - 1))) *
          ∏ p ∈ A_Y, ((p : ℝ) / ((p : ℝ) - 1)) :=
      (Finset.prod_sdiff hsub).symm
    change (∏ p ∈ A_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ B_N, (((p : ℝ) - 2) / ((p : ℝ) - 1))) ≤
      (∏ p ∈ B_N, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹
    rw [hsplit_num, hsplit_den, mul_inv]
    rw [← Finset.prod_inv_distrib (s := B_N \ A_Y), ← Finset.prod_inv_distrib (s := A_Y)]
    have hrearr : (∏ p ∈ A_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        ((∏ p ∈ B_N \ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
          ∏ p ∈ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
        (∏ p ∈ B_N \ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
          ((∏ p ∈ A_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
            ∏ p ∈ A_Y, (((p : ℝ) - 2) / ((p : ℝ) - 1))) := by ring
    rw [hrearr, ← Finset.prod_mul_distrib]
    apply mul_le_mul
    · apply prod_le_prod_nonneg
      · intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        positivity
      · intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [inv_div, div_le_div_iff₀ h1 hp0]
        nlinarith
    · apply prod_le_prod_nonneg
      · intro p hp
        have hpA := Finset.mem_filter.mp hp
        have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA.1).1).1
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
        positivity
      · intro p hp
        have hpA := Finset.mem_filter.mp hp
        have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA.1).1).1
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have h3 : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
          field_simp [h1]; ring
        rw [h3, inv_div, inv_div]
        exact le_of_eq (by field_simp [hp0, h1, h2])
    · apply Finset.prod_nonneg
      intro p hp
      have hpA := Finset.mem_filter.mp hp
      have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA.1).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
      positivity
    · apply Finset.prod_nonneg
      intro p hp
      have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
  have hlog_harm : Real.log ((R : ℝ) / (P_Y : ℝ)) ≤ (harmonic M : ℝ) := by
    have hMPY : (R : ℝ) / (P_Y : ℝ) ≤ (M : ℝ) + 1 := by
      have h1 : R < P_Y * (M + 1) := by
        have hdiv := Nat.lt_div_mul_add hPY_pos (a := R)
        change R < R / P_Y * P_Y + P_Y at hdiv
        dsimp [M]
        nlinarith
      have h1r : (R : ℝ) < (P_Y : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast h1
      exact (div_le_iff₀ (by exact_mod_cast hPY_pos)).mpr (by linarith)
    have hlog1 := Real.log_le_log (div_pos (by exact_mod_cast (lt_of_lt_of_le hPY_pos hR))
      (by exact_mod_cast hPY_pos)) hMPY
    exact hlog1.trans (by simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic M)
  have hK_prod_pos : 0 < ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hD2_ge : (harmonic M : ℝ) * (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ ≤
      ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hK_prod_pos).mpr (by simpa [mul_comm] using hharm_le)
  have hlog_nn : 0 ≤ Real.log ((R : ℝ) / (P_Y : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by exact_mod_cast hPY_pos)]
    simpa using (show (P_Y : ℝ) ≤ (R : ℝ) by exact_mod_cast hR)
  have hD1_nn : 0 ≤ ∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hSY_nn : 0 ≤ ∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    rw [← hS_Y_match]
    refine mul_nonneg hD1_nn (inv_nonneg.mpr (Finset.prod_nonneg (fun p hp => by
      have hp2 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)))
  have hstep1 : (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
      (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) ≤
      (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    calc (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
          (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1)))
        = (1 / 2 : ℝ) * (∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
            ((∏ p ∈ ((Finset.Icc 3 Y).filter Nat.Prime).filter (fun p => p ∣ N),
                (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
              (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1)))) := by
            rw [hS_Y_split]; ring
      _ ≤ (1 / 2 : ℝ) * (∏ p ∈ S_Y, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
            (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ :=
            mul_le_mul_of_nonneg_left hN_match (mul_nonneg (by norm_num) hSY_nn)
      _ = (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
            rw [hK_prod, ← hS_Y_match, mul_inv, mul_inv]
            ring
  have hstep2 : Real.log ((R : ℝ) / (P_Y : ℝ)) *
      (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ ≤ ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ :=
    (mul_le_mul_of_nonneg_right hlog_harm (inv_nonneg.mpr hK_prod_pos.le)).trans hD2_ge
  calc (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
        Real.log ((R : ℝ) / (P_Y : ℝ))
      ≤ ((∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹) *
          Real.log ((R : ℝ) / (P_Y : ℝ)) :=
        mul_le_mul_of_nonneg_right hstep1 hlog_nn
    _ = (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (Real.log ((R : ℝ) / (P_Y : ℝ)) * (∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹) := by
        ring
    _ ≤ (∏ p ∈ S_Y, (((p : ℝ) - 1) / ((p : ℝ) - 2))) * ∑ d₂ ∈ D2, (psiSieve d₂)⁻¹ :=
        mul_le_mul_of_nonneg_left hstep2 hD1_nn
    _ ≤ selbergG N R := hG_ge

/-! ### Part B: Optimal Selberg upper sieve identity and remainder bound -/

def lambda (N R d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / selbergG N R *
    ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹

lemma lambda_one {N R : ℕ} (hR : 1 ≤ R) : lambda N R 1 = 1 := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  unfold lambda
  have hf : (Dset N R).filter (fun m => 1 ∣ m) = Dset N R := by
    ext m; simp
  rw [hf, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
  change (1 : ℝ) * (1 : ℝ) / selbergG N R * selbergG N R = 1
  have hG0 : selbergG N R ≠ 0 := by linarith
  field_simp [hG0]

lemma sum_divisors_moebius_real (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)
  have hz := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y =>
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) x) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) y))] at hz
  have h1 : (1 : ArithmeticFunction ℝ) n = if n = 1 then 1 else 0 := by
    by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [ArithmeticFunction.one_apply_ne hn1, hn1]
  rw [h1] at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro d hd
  have hqd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)).ne'
  simp [ArithmeticFunction.zeta_apply, hqd]

lemma sum_div_totient_eq_mu_div_psi {N R m : ℕ} (hN : Even N) (hR : 1 ≤ R)
    (hm : m ∈ Dset N R) :
    (∑ d ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d / (d.totient : ℝ)) =
      (ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m) := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  have hG0 : selbergG N R ≠ 0 := by linarith
  have hm_pos : 1 ≤ m := (mem_Dset_iff.mp hm).1
  have hm_cop : Nat.Coprime m N := (mem_Dset_iff.mp hm).2.2.2
  have hpsi_pos : 0 < psiSieve m := psiSieve_pos hN hm_cop
  have hstep1 : (∑ d ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d / (d.totient : ℝ)) =
      (selbergG N R)⁻¹ * ∑ d ∈ (Dset N R).filter (fun d => m ∣ d),
        ∑ k ∈ (Dset N R).filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_pos : 1 ≤ d := (mem_Dset_iff.mp (Finset.mem_filter.mp hd).1).1
    have htot0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd_pos).ne'
    unfold lambda
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [htot0, hG0]
  rw [hstep1]
  have hswap : (∑ d ∈ (Dset N R).filter (fun d => m ∣ d),
      ∑ k ∈ (Dset N R).filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹) =
      ∑ k ∈ (Dset N R).filter (fun k => m ∣ k),
        (psiSieve k)⁻¹ * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) := by
    let P1 := (Dset N R).filter (fun d => m ∣ d)
    let P2 := (Dset N R).filter (fun k => m ∣ k)
    have hleft : (∑ d ∈ P1, ∑ k ∈ (Dset N R).filter (fun k => d ∣ k),
        (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹) =
        ∑ d ∈ P1, ∑ k ∈ P2, if d ∣ k then (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hmd : m ∣ d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [P2, Finset.mem_filter]
      exact ⟨fun ⟨hkD, hdk⟩ => ⟨⟨hkD, hmd.trans hdk⟩, hdk⟩, fun ⟨⟨hkD, _⟩, hdk⟩ => ⟨hkD, hdk⟩⟩
    have hright : (∑ k ∈ P2, (psiSieve k)⁻¹ *
        ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ)) =
        ∑ k ∈ P2, ∑ d ∈ P1, if d ∣ k then (ArithmeticFunction.moebius d : ℝ) * (psiSieve k)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkD := (Finset.mem_filter.mp hk).1
      have hk_pos : 1 ≤ k := (mem_Dset_iff.mp hkD).1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hf : P1.filter (fun d => d ∣ k) = k.divisors.filter (fun d => m ∣ d) := by
        ext d
        simp only [P1, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, hmd⟩, hdk⟩
          exact ⟨⟨hdk, by omega⟩, hmd⟩
        · rintro ⟨⟨hdk, _⟩, hmd⟩
          exact ⟨⟨dvd_mem_Dset hkD hdk, hmd⟩, hdk⟩
      rw [hf]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hleft, Finset.sum_comm, ← hright]
  rw [hswap]
  have hinner : ∀ k ∈ (Dset N R).filter (fun k => m ∣ k),
      (psiSieve k)⁻¹ * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
      if k = m then (ArithmeticFunction.moebius m : ℝ) * (psiSieve m)⁻¹ else 0 := by
    intro k hk
    have hkD := (Finset.mem_filter.mp hk).1
    have hmk := (Finset.mem_filter.mp hk).2
    have hk_pos : 1 ≤ k := (mem_Dset_iff.mp hkD).1
    have hk_sq : Squarefree k := (mem_Dset_iff.mp hkD).2.2.1
    have hdiv_bij : ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
        ∑ e ∈ (k / m).divisors, (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius e : ℝ) := by
      refine Finset.sum_bij (fun d _ => d / m) ?_ ?_ ?_ ?_
      · intro d hd
        have hdm := (Finset.mem_filter.mp hd).2
        have hdk := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hdm hdk,
          (Nat.div_pos (Nat.le_of_dvd hk_pos hmk) hm_pos).ne'⟩
      · intro a ha b hb hab
        have ham := (Finset.mem_filter.mp ha).2
        have hbm := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' ham, ← Nat.mul_div_cancel' hbm, hab]
      · intro e he
        have he_dvd := Nat.dvd_of_mem_divisors he
        have hm_dvd_me : m ∣ m * e := dvd_mul_right m e
        have hme_dvd_k : m * e ∣ k := by
          have := Nat.mul_dvd_mul_left m he_dvd
          rwa [Nat.mul_div_cancel' hmk] at this
        exact ⟨m * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hme_dvd_k, by omega⟩, hm_dvd_me⟩,
          Nat.mul_div_cancel_left e hm_pos⟩
      · intro d hd
        have hdm := (Finset.mem_filter.mp hd).2
        have hdk := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hmd_eq : m * (d / m) = d := Nat.mul_div_cancel' hdm
        have hcop_me : Nat.Coprime m (d / m) := by
          have hd_sq := hk_sq.squarefree_of_dvd hdk
          rw [← hmd_eq] at hd_sq
          exact Nat.coprime_of_squarefree_mul hd_sq
        conv_lhs => rw [← hmd_eq]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_me, Int.cast_mul]
    rw [hdiv_bij, ← Finset.mul_sum,
        sum_divisors_moebius_real (k / m) (Nat.div_pos (Nat.le_of_dvd hk_pos hmk) hm_pos)]
    have hkm_iff : k / m = 1 ↔ k = m := by
      constructor
      · intro h
        have := congrArg (m * ·) h
        simpa [Nat.mul_div_cancel' hmk] using this
      · rintro rfl
        exact Nat.div_self hm_pos
    simp only [hkm_iff]
    split_ifs with hkm
    · subst hkm; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_filter.mpr ⟨hm, dvd_rfl⟩)]
  field_simp [hG0, hpsi_pos.ne']

lemma totient_lcm_mul_gcd_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ((Nat.lcm a b).totient : ℝ) * ((Nat.gcd a b).totient : ℝ) =
      (a.totient : ℝ) * (b.totient : ℝ) := by
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hgcd0 : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)).ne'
  have hlcm_sq : Squarefree (Nat.lcm a b) := by
    rw [Nat.squarefree_iff_factorization_le_one hlcm0]
    intro p
    by_cases hp : p.Prime
    · have ha1 := (Nat.squarefree_iff_factorization_le_one ha0).mp ha p
      have hb1 := (Nat.squarefree_iff_factorization_le_one hb0).mp hb p
      rw [Nat.factorization_lcm ha0 hb0]
      simp [max_le_iff, ha1, hb1]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hgcd_sq : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  rw [totient_eq_prod_sub_one_of_squarefree hlcm_sq hlcm0,
      totient_eq_prod_sub_one_of_squarefree hgcd_sq hgcd0,
      totient_eq_prod_sub_one_of_squarefree ha ha0,
      totient_eq_prod_sub_one_of_squarefree hb hb0]
  have hlcm_pf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_union]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      rcases hp.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul a b)) with ha_d | hb_d
      · left; exact ⟨hp, ha_d, ha0⟩
      · right; exact ⟨hp, hb_d, hb0⟩
    · rintro (⟨hp, ha_d, _⟩ | ⟨hp, hb_d, _⟩)
      · exact ⟨hp, ha_d.trans (Nat.dvd_lcm_left a b), hlcm0⟩
      · exact ⟨hp, hb_d.trans (Nat.dvd_lcm_right a b), hlcm0⟩
  have hgcd_pf : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_inter, Nat.dvd_gcd_iff]
    tauto
  rw [hlcm_pf, hgcd_pf, Finset.prod_union_inter]

lemma totient_eq_sum_psiSieve_divisors {g : ℕ} (hg : Squarefree g) (hg0 : g ≠ 0) :
    (g.totient : ℝ) = ∑ m ∈ g.divisors, psiSieve m := by
  rw [totient_eq_prod_sub_one_of_squarefree hg hg0]
  have hpa := Finset.prod_one_add (f := fun p : ℕ => (p : ℝ) - 2) g.primeFactors
  have heq : ∏ p ∈ g.primeFactors, ((p : ℝ) - 1) =
      ∏ p ∈ g.primeFactors, (1 + ((p : ℝ) - 2)) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [heq, hpa]
  refine (Finset.sum_bij (fun m _ => m.primeFactors) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hm) hg0
  · intro a ha b hb hab
    have hasq := hg.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hbsq := hg.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [← Nat.prod_primeFactors_of_squarefree hasq,
        ← Nat.prod_primeFactors_of_squarefree hbsq, hab]
  · intro T hT
    have hT' : T ⊆ g.primeFactors := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, hg0⟩, primeFactors_prod_primes T hT_pr⟩
    calc ∏ p ∈ T, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hT'
      _ = g := Nat.prod_primeFactors_of_squarefree hg
  · intro m _
    rfl

lemma selberg_main_form {N R : ℕ} (hN : Even N) (hR : 1 ≤ R) :
    (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) =
      (selbergG N R)⁻¹ := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  have hG0 : selbergG N R ≠ 0 := by linarith
  have hrew : ∀ d₁ ∈ Dset N R, ∀ d₂ ∈ Dset N R,
      lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
      ∑ m ∈ (Nat.gcd d₁ d₂).divisors,
        psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := mem_Dset_iff.mp hd₁
    have h2 := mem_Dset_iff.mp hd₂
    have ht1 : (d₁.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h1.1).ne'
    have ht2 : (d₂.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h2.1).ne'
    have htlcm : ((Nat.lcm d₁ d₂).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)))).ne'
    have hg_sq : Squarefree (Nat.gcd d₁ d₂) := h1.2.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hg0 : Nat.gcd d₁ d₂ ≠ 0 := (Nat.gcd_pos_of_pos_left d₂ h1.1).ne'
    have htot := totient_lcm_mul_gcd_of_squarefree h1.2.2.1 h2.2.2.1 (by omega) (by omega)
    have hsum_g : ((Nat.gcd d₁ d₂).totient : ℝ) = ∑ m ∈ (Nat.gcd d₁ d₂).divisors, psiSieve m :=
      totient_eq_sum_psiSieve_divisors hg_sq hg0
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← hsum_g]
    have hdiv_eq : ((Nat.gcd d₁ d₂).totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ)) =
        ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ := by
      rw [← htot]
      field_simp [htlcm, (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hg0)).ne' :
        ((Nat.gcd d₁ d₂).totient : ℝ) ≠ 0)]
    calc lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)
        = lambda N R d₁ * lambda N R d₂ * ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ = lambda N R d₁ * lambda N R d₂ *
            (((Nat.gcd d₁ d₂).totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ))) := by
          rw [hdiv_eq]
      _ = ((Nat.gcd d₁ d₂).totient : ℝ) * (lambda N R d₁ / (d₁.totient : ℝ)) *
            (lambda N R d₂ / (d₂.totient : ℝ)) := by
          field_simp [ht1, ht2]
  have h1 : (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) =
      ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R, ∑ m ∈ Dset N R,
        if m ∣ d₁ ∧ m ∣ d₂ then
          psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
        else 0 := by
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    rw [hrew d₁ hd₁ d₂ hd₂, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hd₁_pos : 1 ≤ d₁ := (mem_Dset_iff.mp hd₁).1
    have hg0 : Nat.gcd d₁ d₂ ≠ 0 := (Nat.gcd_pos_of_pos_left d₂ hd₁_pos).ne'
    constructor
    · rintro ⟨⟨hm1, hm2⟩, _⟩
      exact ⟨dvd_mem_Dset hd₁ hm1, hm1, hm2⟩
    · rintro ⟨_, hm1, hm2⟩
      exact ⟨⟨hm1, hm2⟩, hg0⟩
  have h2 : (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R, ∑ m ∈ Dset N R,
        if m ∣ d₁ ∧ m ∣ d₂ then
          psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
        else 0) =
      ∑ m ∈ Dset N R, psiSieve m *
        (∑ d₁ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₁ / (d₁.totient : ℝ)) *
        (∑ d₂ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₂ / (d₂.totient : ℝ)) := by
    have hinner_swap : ∀ d₁ ∈ Dset N R,
        (∑ d₂ ∈ Dset N R, ∑ m ∈ Dset N R,
          if m ∣ d₁ ∧ m ∣ d₂ then
            psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
          else 0) =
        ∑ m ∈ Dset N R, ∑ d₂ ∈ Dset N R,
          if m ∣ d₁ ∧ m ∣ d₂ then
            psiSieve m * (lambda N R d₁ / (d₁.totient : ℝ)) * (lambda N R d₂ / (d₂.totient : ℝ))
          else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hinner_swap, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    conv_rhs =>
      arg 1
      rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₂ _
    by_cases hm1 : m ∣ d₁ <;> by_cases hm2 : m ∣ d₂ <;> simp [hm1, hm2, mul_assoc, mul_comm]
  rw [h1, h2]
  calc ∑ m ∈ Dset N R, psiSieve m *
          (∑ d₁ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₁ / (d₁.totient : ℝ)) *
          (∑ d₂ ∈ (Dset N R).filter (fun d => m ∣ d), lambda N R d₂ / (d₂.totient : ℝ))
      = ∑ m ∈ Dset N R, psiSieve m *
          ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m)) *
          ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [sum_div_totient_eq_mu_div_psi hN hR hm]
    _ = (selbergG N R)⁻¹ ^ 2 * ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_sq : Squarefree m := (mem_Dset_iff.mp hm).2.2.1
        have hm_cop : Nat.Coprime m N := (mem_Dset_iff.mp hm).2.2.2
        have hpsi0 : psiSieve m ≠ 0 := (psiSieve_pos hN hm_cop).ne'
        have hmu_sq : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hm_sq]
          have h1z : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors m) ^ 2 = 1 := by
            rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors m) with h | h <;>
              rw [h] <;> norm_num
          exact_mod_cast h1z
        calc psiSieve m * ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m)) *
              ((ArithmeticFunction.moebius m : ℝ) / (selbergG N R * psiSieve m))
            = (ArithmeticFunction.moebius m : ℝ) ^ 2 * ((selbergG N R)⁻¹ ^ 2 * (psiSieve m)⁻¹) := by
              field_simp [hG0, hpsi0]
          _ = _ := by rw [hmu_sq, one_mul]
    _ = (selbergG N R)⁻¹ := by
        change (selbergG N R)⁻¹ ^ 2 * selbergG N R = (selbergG N R)⁻¹
        field_simp [hG0]

lemma abs_lambda_le_one {N R d : ℕ} (hN : Even N) (hR : 1 ≤ R) (hd : d ∈ Dset N R) :
    |lambda N R d| ≤ 1 := by
  have hG : 1 ≤ selbergG N R := one_le_selbergG hR
  have hG0 : selbergG N R ≠ 0 := by linarith
  have hd_mem := mem_Dset_iff.mp hd
  have hd_pos : 1 ≤ d := hd_mem.1
  have hd_sq : Squarefree d := hd_mem.2.2.1
  have hd_cop : Nat.Coprime d N := hd_mem.2.2.2
  have hpsi_d_pos : 0 < psiSieve d := psiSieve_pos hN hd_cop
  have htot_abs : |(d.totient : ℝ)| = d.totient := abs_of_nonneg (Nat.cast_nonneg _)
  have hG_abs : |selbergG N R| = selbergG N R := abs_of_pos (by linarith : 0 < selbergG N R)
  unfold lambda
  rw [abs_mul, abs_div, abs_mul, htot_abs, hG_abs]
  have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hsum_nn : 0 ≤ ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹ :=
    Finset.sum_nonneg (fun m hm =>
      (inv_pos.mpr (psiSieve_pos hN (mem_Dset_iff.mp (Finset.mem_filter.mp hm).1).2.2.2)).le)
  rw [abs_of_nonneg hsum_nn]
  have htot_div_psi : (d.totient : ℝ) / psiSieve d = ∑ a ∈ d.divisors, (psiSieve a)⁻¹ := by
    rw [totient_eq_prod_sub_one_of_squarefree hd_sq (by omega)]
    unfold psiSieve
    rw [← Finset.prod_div_distrib]
    have hprod_eq : ∏ p ∈ d.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - 2)⁻¹) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 < p := odd_prime_of_coprime_even hN hd_cop hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hprod_eq, Finset.prod_one_add]
    refine (Finset.sum_bij (fun a _ => a.primeFactors) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) (by omega)
    · intro a ha b hb hab
      have hasq := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
      have hbsq := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
      rw [← Nat.prod_primeFactors_of_squarefree hasq,
          ← Nat.prod_primeFactors_of_squarefree hbsq, hab]
    · intro T hT
      have hT' : T ⊆ d.primeFactors := Finset.mem_powerset.mp hT
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
      refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, by omega⟩, primeFactors_prod_primes T hT_pr⟩
      calc ∏ p ∈ T, p ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hT'
        _ = d := Nat.prod_primeFactors_of_squarefree hd_sq
    · intro a _
      rw [Finset.prod_inv_distrib]
  let Kset := (Dset N (R / d)).filter (fun k => Nat.Coprime k d)
  have hsub_sum : ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹ =
      (psiSieve d)⁻¹ * ∑ k ∈ Kset, (psiSieve k)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      have hmD := (Finset.mem_filter.mp hm).1
      have hdm := (Finset.mem_filter.mp hm).2
      have hm_mem := mem_Dset_iff.mp hmD
      have hdk : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hk_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm_mem.1 hdm) hd_pos
      have hk_le : m / d ≤ R / d := Nat.div_le_div_right hm_mem.2.1
      have hk_sq : Squarefree (m / d) := hm_mem.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm)
      have hk_copN : Nat.Coprime (m / d) N := hm_mem.2.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hdm)
      have hk_copd : Nat.Coprime (m / d) d := by
        have hsq' := hm_mem.2.2.1
        rw [← hdk] at hsq'
        exact (Nat.coprime_of_squarefree_mul hsq').symm
      exact Finset.mem_filter.mpr ⟨mem_Dset_iff.mpr ⟨hk_pos, hk_le, hk_sq, hk_copN⟩, hk_copd⟩
    · intro a ha b hb hab
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
    · intro k hk
      have hkD := (Finset.mem_filter.mp hk).1
      have hk_copd := (Finset.mem_filter.mp hk).2
      have hk_mem := mem_Dset_iff.mp hkD
      have hm_pos : 1 ≤ d * k := Nat.mul_pos hd_pos hk_mem.1
      have hm_le : d * k ≤ R := (Nat.mul_le_mul_left d hk_mem.2.1).trans (Nat.mul_div_le R d)
      have hm_sq : Squarefree (d * k) := (Nat.squarefree_mul hk_copd.symm).mpr ⟨hd_sq, hk_mem.2.2.1⟩
      have hm_copN : Nat.Coprime (d * k) N := Nat.Coprime.mul_left hd_cop hk_mem.2.2.2
      exact ⟨d * k, Finset.mem_filter.mpr ⟨mem_Dset_iff.mpr ⟨hm_pos, hm_le, hm_sq, hm_copN⟩,
        dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd_pos⟩
    · intro m hm
      have hmD := (Finset.mem_filter.mp hm).1
      have hdm := (Finset.mem_filter.mp hm).2
      have hm_mem := mem_Dset_iff.mp hmD
      have hdk : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hk_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm_mem.1 hdm) hd_pos
      have hk_copd : Nat.Coprime (m / d) d := by
        have hsq' := hm_mem.2.2.1
        rw [← hdk] at hsq'
        exact (Nat.coprime_of_squarefree_mul hsq').symm
      conv_lhs => rw [← hdk]
      rw [psiSieve_mul_of_coprime (by omega) (by omega) hk_copd.symm, mul_inv]
  have hprod_le_G : (∑ a ∈ d.divisors, (psiSieve a)⁻¹) * (∑ k ∈ Kset, (psiSieve k)⁻¹) ≤
      selbergG N R := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
    have hmem : ∀ x ∈ d.divisors ×ˢ Kset, f x ∈ Dset N R := by
      rintro ⟨a, k⟩ hx
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hx
      have ha_dvd : a ∣ d := Nat.dvd_of_mem_divisors ha
      have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
      have ha_le : a ≤ d := Nat.le_of_dvd hd_pos ha_dvd
      have hk_f := Finset.mem_filter.mp hk
      have hk_mem := mem_Dset_iff.mp hk_f.1
      have hcop_ak : Nat.Coprime a k := hk_f.2.symm.coprime_dvd_left ha_dvd
      apply mem_Dset_iff.mpr
      refine ⟨Nat.mul_pos ha_pos hk_mem.1, ?_,
        (Nat.squarefree_mul hcop_ak).mpr ⟨hd_sq.squarefree_of_dvd ha_dvd, hk_mem.2.2.1⟩,
        Nat.Coprime.mul_left (hd_cop.coprime_dvd_left ha_dvd) hk_mem.2.2.2⟩
      calc a * k ≤ d * (R / d) := Nat.mul_le_mul ha_le hk_mem.2.1
        _ ≤ R := Nat.mul_div_le R d
    have himg : (∑ x ∈ d.divisors ×ˢ Kset, (psiSieve (f x))⁻¹) =
        ∑ m ∈ (d.divisors ×ˢ Kset).image f, (psiSieve m)⁻¹ := by
      refine (Finset.sum_image (f := fun m => (psiSieve m)⁻¹) ?_).symm
      rintro ⟨a₁, k₁⟩ ha ⟨a₂, k₂⟩ hb hab
      obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp ha
      obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp hb
      have h1_dvd : a₁ ∣ d := Nat.dvd_of_mem_divisors ha₁
      have h2_dvd : a₂ ∣ d := Nat.dvd_of_mem_divisors ha₂
      have hcop1 : Nat.Coprime k₁ d := (Finset.mem_filter.mp hk₁).2
      have hcop2 : Nat.Coprime k₂ d := (Finset.mem_filter.mp hk₂).2
      have hg1 : Nat.gcd (a₁ * k₁) d = a₁ := gcd_mul_coprime_cancel h1_dvd hcop1
      have hg2 : Nat.gcd (a₂ * k₂) d = a₂ := gcd_mul_coprime_cancel h2_dvd hcop2
      have ha_eq : a₁ = a₂ := by
        calc a₁ = Nat.gcd (a₁ * k₁) d := hg1.symm
          _ = Nat.gcd (a₂ * k₂) d := by rw [show a₁ * k₁ = a₂ * k₂ from hab]
          _ = a₂ := hg2
      have ha₁_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (by simpa [f, ha_eq] using hab)
      exact Prod.ext ha_eq hk_eq
    calc ∑ x ∈ d.divisors ×ˢ Kset, (psiSieve (x.1 : ℕ))⁻¹ * (psiSieve x.2)⁻¹
        = ∑ x ∈ d.divisors ×ˢ Kset, (psiSieve (f x))⁻¹ := by
          apply Finset.sum_congr rfl
          rintro ⟨a, k⟩ hx
          obtain ⟨ha, hk⟩ := Finset.mem_product.mp hx
          have ha_pos : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
          have hk_pos : k ≠ 0 := by
            have := (mem_Dset_iff.mp (Finset.mem_filter.mp hk).1).1
            omega
          have hcop : Nat.Coprime a k :=
            (Finset.mem_filter.mp hk).2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
          rw [← mul_inv, psiSieve_mul_of_coprime ha_pos hk_pos hcop]
      _ = ∑ m ∈ (d.divisors ×ˢ Kset).image f, (psiSieve m)⁻¹ := himg
      _ ≤ ∑ m ∈ Dset N R, (psiSieve m)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
            exact hmem x hx
          · intro m hm _
            exact (inv_pos.mpr (psiSieve_pos hN (mem_Dset_iff.mp hm).2.2.2)).le
  calc |(ArithmeticFunction.moebius d : ℝ)| * (d.totient : ℝ) / selbergG N R *
        ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹
      ≤ 1 * (d.totient : ℝ) / selbergG N R *
          ∑ m ∈ (Dset N R).filter (fun m => d ∣ m), (psiSieve m)⁻¹ := by
        gcongr
    _ = (selbergG N R)⁻¹ * ((∑ a ∈ d.divisors, (psiSieve a)⁻¹) * ∑ k ∈ Kset, (psiSieve k)⁻¹) := by
        rw [hsub_sum, ← htot_div_psi]
        field_simp [hG0, hpsi_d_pos.ne']
    _ ≤ (selbergG N R)⁻¹ * selbergG N R := by
        gcongr
    _ = 1 := inv_mul_cancel₀ hG0

lemma lcm_pair_card_le_three_pow {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ((d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d)).card ≤
      3 ^ d.primeFactors.card := by
  let S := d.primeFactors
  let f : (ℕ × ℕ) → (S → Fin 3) := fun x p =>
    if (p : ℕ) ∣ x.1 then (if (p : ℕ) ∣ x.2 then 2 else 1) else 0
  have hinj : Set.InjOn f
      (((d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
    have ha_mem := Finset.mem_filter.mp ha
    have hb_mem := Finset.mem_filter.mp hb
    have ha1_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp ha_mem.1).1
    have ha2_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp ha_mem.1).2
    have hb1_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hb_mem.1).1
    have hb2_d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hb_mem.1).2
    have eq_of_dvd : ∀ x y : ℕ, x ∣ d → y ∣ d → (∀ p ∈ S, p ∣ x ↔ p ∣ y) → x = y := by
      intro x y hx hy hiff
      have hx0 : x ≠ 0 := (Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero hd0)).ne'
      have hy0 : y ≠ 0 := (Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hd0)).ne'
      have hxsq := hd.squarefree_of_dvd hx
      have hysq := hd.squarefree_of_dvd hy
      rw [← Nat.prod_primeFactors_of_squarefree hxsq, ← Nat.prod_primeFactors_of_squarefree hysq]
      congr 1
      ext p
      simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hpx, _⟩
        exact ⟨hp, (hiff p (Nat.mem_primeFactors.mpr ⟨hp, hpx.trans hx, hd0⟩)).mp hpx, hy0⟩
      · rintro ⟨hp, hpy, _⟩
        exact ⟨hp, (hiff p (Nat.mem_primeFactors.mpr ⟨hp, hpy.trans hy, hd0⟩)).mpr hpy, hx0⟩
    have h1 : a₁ = b₁ := eq_of_dvd a₁ b₁ ha1_d hb1_d (fun p hp => by
      have hval := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
      dsimp [f] at hval
      by_cases ha1 : p ∣ a₁ <;> by_cases hb1 : p ∣ b₁ <;>
        by_cases ha2 : p ∣ a₂ <;> by_cases hb2 : p ∣ b₂ <;>
        simp [ha1, hb1, ha2, hb2] at hval <;> omega)
    have h2 : a₂ = b₂ := eq_of_dvd a₂ b₂ ha2_d hb2_d (fun p hp => by
      have hval := congrArg Fin.val (congrFun hab ⟨p, hp⟩)
      have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have ha_lcm : p ∣ Nat.lcm a₁ a₂ := ha_mem.2.symm ▸ hp_dvd
      have hb_lcm : p ∣ Nat.lcm b₁ b₂ := hb_mem.2.symm ▸ hp_dvd
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have ha12 : p ∣ a₁ ∨ p ∣ a₂ := hp_pr.dvd_mul.mp (ha_lcm.trans (Nat.lcm_dvd_mul a₁ a₂))
      have hb12 : p ∣ b₁ ∨ p ∣ b₂ := hp_pr.dvd_mul.mp (hb_lcm.trans (Nat.lcm_dvd_mul b₁ b₂))
      dsimp [f] at hval
      by_cases ha1 : p ∣ a₁ <;> by_cases hb1 : p ∣ b₁ <;>
        by_cases ha2 : p ∣ a₂ <;> by_cases hb2 : p ∣ b₂ <;>
        simp [ha1, hb1, ha2, hb2] at hval <;> omega)
    exact Prod.ext h1 h2
  calc ((d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d)).card
      ≤ (Finset.univ : Finset (S → Fin 3)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = 3 ^ S.card := by simp

def DsetSquare (N R : ℕ) : Finset ℕ :=
  (Dset N (R ^ 2)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R)

def pairRem (B : Finset (ℕ × ℕ)) (N d : ℕ) : ℝ :=
  ((B.filter (fun x => Nat.ModEq d (x.1 * x.2) N)).card : ℝ) -
    (B.card : ℝ) / (d.totient : ℝ)

lemma selberg_upper_sieve {N R : ℕ} (hN : Even N) (hR : 1 ≤ R) (B : Finset (ℕ × ℕ)) :
    (∑ x ∈ B, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2) ≤
      (B.card : ℝ) / selbergG N R +
        ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
  have hexp : (∑ x ∈ B, (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2) =
      ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ *
          ((B.filter (fun x => Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N)).card : ℝ) := by
    have hsq : ∀ x ∈ B,
        (∑ d ∈ (Dset N R).filter (fun d => Nat.ModEq d (x.1 * x.2) N), lambda N R d) ^ 2 =
        ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
          if Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N then lambda N R d₁ * lambda N R d₂ else 0 := by
      intro x _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ _
      have hlcm_iff : Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N ↔
          Nat.ModEq d₁ (x.1 * x.2) N ∧ Nat.ModEq d₂ (x.1 * x.2) N := by
        rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
        simp only [Int.modEq_iff_dvd, Int.ofNat_dvd_left, Nat.lcm_dvd_iff]
      by_cases h1 : Nat.ModEq d₁ (x.1 * x.2) N <;> by_cases h2 : Nat.ModEq d₂ (x.1 * x.2) N <;>
        simp [hlcm_iff, h1, h2]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap2 : ∀ d₁ ∈ Dset N R,
        (∑ x ∈ B, ∑ d₂ ∈ Dset N R,
          if Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N then lambda N R d₁ * lambda N R d₂ else 0) =
        ∑ d₂ ∈ Dset N R, ∑ x ∈ B,
          if Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N then lambda N R d₁ * lambda N R d₂ else 0 :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap2]
    apply Finset.sum_congr rfl
    intro d₁ _
    apply Finset.sum_congr rfl
    intro d₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  have hsplit : (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ *
          ((B.filter (fun x => Nat.ModEq (Nat.lcm d₁ d₂) (x.1 * x.2) N)).card : ℝ)) =
      (B.card : ℝ) * (∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
      ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
        lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d₂ _
    unfold pairRem
    ring
  rw [hsplit, selberg_main_form hN hR, ← div_eq_mul_inv]
  have hlcm_mem : ∀ d₁ ∈ Dset N R, ∀ d₂ ∈ Dset N R, Nat.lcm d₁ d₂ ∈ DsetSquare N R := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := mem_Dset_iff.mp hd₁
    have h2 := mem_Dset_iff.mp hd₂
    have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm_ne : Nat.lcm d₁ d₂ ≠ 0 := by omega
    have hlcm_le : Nat.lcm d₁ d₂ ≤ R ^ 2 := by
      calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.lcm_le_mul (by omega) (by omega)
        _ ≤ R * R := Nat.mul_le_mul h1.2.1 h2.2.1
        _ = R ^ 2 := (sq R).symm
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_factorization_le_one hlcm_ne]
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_lcm (by omega) (by omega)]
        simp [max_le_iff, (Nat.squarefree_iff_factorization_le_one (by omega)).mp h1.2.2.1 p,
          (Nat.squarefree_iff_factorization_le_one (by omega)).mp h2.2.2.1 p]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hlcm_cop : Nat.Coprime (Nat.lcm d₁ d₂) N :=
      (Nat.Coprime.mul_left h1.2.2.2 h2.2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
    refine Finset.mem_filter.mpr ⟨mem_Dset_iff.mpr ⟨hlcm_pos, hlcm_le, hlcm_sq, hlcm_cop⟩, ?_⟩
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rcases hp_pr.dvd_mul.mp (hp_dvd.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
    · exact (Nat.le_of_dvd h1.1 h).trans h1.2.1
    · exact (Nat.le_of_dvd h2.1 h).trans h2.2.1
  have herr_le : ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
          lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂) ≤
      ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
    calc ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R,
            lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂)
        ≤ ∑ d₁ ∈ Dset N R, ∑ d₂ ∈ Dset N R, |pairRem B N (Nat.lcm d₁ d₂)| := by
          apply Finset.sum_le_sum
          intro d₁ hd₁
          apply Finset.sum_le_sum
          intro d₂ hd₂
          calc lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂)
              ≤ |lambda N R d₁ * lambda N R d₂ * pairRem B N (Nat.lcm d₁ d₂)| := le_abs_self _
            _ = |lambda N R d₁| * |lambda N R d₂| * |pairRem B N (Nat.lcm d₁ d₂)| := by
                rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 * |pairRem B N (Nat.lcm d₁ d₂)| := by
                gcongr
                · exact abs_lambda_le_one hN hR hd₁
                · exact abs_lambda_le_one hN hR hd₂
            _ = |pairRem B N (Nat.lcm d₁ d₂)| := by ring
      _ = ∑ x ∈ (Dset N R) ×ˢ (Dset N R), |pairRem B N (Nat.lcm x.1 x.2)| :=
          (Finset.sum_product' _ _ _).symm
      _ = ∑ d ∈ DsetSquare N R,
            ∑ x ∈ ((Dset N R) ×ˢ (Dset N R)).filter (fun x => Nat.lcm x.1 x.2 = d),
              |pairRem B N d| := by
          symm
          calc ∑ d ∈ DsetSquare N R,
                ∑ x ∈ ((Dset N R) ×ˢ (Dset N R)).filter (fun x => Nat.lcm x.1 x.2 = d),
                  |pairRem B N d|
              = ∑ d ∈ DsetSquare N R, ∑ x ∈ (Dset N R) ×ˢ (Dset N R),
                  if Nat.lcm x.1 x.2 = d then |pairRem B N d| else 0 := by
                apply Finset.sum_congr rfl
                intro d _
                exact Finset.sum_filter _ _
            _ = ∑ x ∈ (Dset N R) ×ˢ (Dset N R), ∑ d ∈ DsetSquare N R,
                  if Nat.lcm x.1 x.2 = d then |pairRem B N d| else 0 := Finset.sum_comm
            _ = ∑ x ∈ (Dset N R) ×ˢ (Dset N R), |pairRem B N (Nat.lcm x.1 x.2)| := by
                apply Finset.sum_congr rfl
                intro x hx
                have hmem := hlcm_mem x.1 (Finset.mem_product.mp hx).1 x.2 (Finset.mem_product.mp hx).2
                have hite : (∑ d ∈ DsetSquare N R,
                    if Nat.lcm x.1 x.2 = d then |pairRem B N d| else 0) =
                    if Nat.lcm x.1 x.2 ∈ DsetSquare N R then |pairRem B N (Nat.lcm x.1 x.2)| else 0 := by
                  simp only [Finset.sum_ite_eq]
                rw [hite]
                simp only [hmem, ite_true]
      _ ≤ ∑ d ∈ DsetSquare N R, (3 : ℝ) ^ d.primeFactors.card * |pairRem B N d| := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hd_mem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
          have hd0 : d ≠ 0 := by have := hd_mem.1; omega
          have hsub : ((Dset N R) ×ˢ (Dset N R)).filter (fun x => Nat.lcm x.1 x.2 = d) ⊆
              (d.divisors ×ˢ d.divisors).filter (fun x => Nat.lcm x.1 x.2 = d) := by
            intro x hx
            have hxf := Finset.mem_filter.mp hx
            have hlcm : Nat.lcm x.1 x.2 = d := hxf.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
              Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left x.1 x.2, hd0⟩,
              Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right x.1 x.2, hd0⟩⟩, hlcm⟩
          have hle := (Finset.card_le_card hsub).trans (lcm_pair_card_le_three_pow hd_mem.2.2.1 hd0)
          exact_mod_cast hle
  linarith
end
end ChenG3SwitchedUpper
