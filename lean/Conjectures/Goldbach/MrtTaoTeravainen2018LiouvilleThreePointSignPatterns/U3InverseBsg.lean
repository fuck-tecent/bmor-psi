import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseEnergy
import Conjectures.Goldbach.BalogSzemeredi1994Gowers1998AdditiveEnergyStructure
import Conjectures.Goldbach.Bogolyubov1939BohrSetIn4FoldSumset

/-! # BSG on Frequency Graphs, Pointwise Sumset Helpers, and Bogolyubov Bridge -/

namespace MrtTt2018

open scoped Pointwise

noncomputable section

/-- Exact local additivity of `M : ZMod P → ZMod P` on `BohrSet S ρ`. -/
def IsLocAdd {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (ρ : ℝ) (M : ZMod P → ZMod P) : Prop :=
  ∀ x ∈ BohrSet S ρ, ∀ y ∈ BohrSet S ρ, x + y ∈ BohrSet S ρ → M (x + y) = M x + M y

lemma bohrSet_subset_of_subset {P : ℕ} [NeZero P] {S₁ S₂ : Finset (ZMod P)} {ρ : ℝ}
    (hS : S₁ ⊆ S₂) : BohrSet S₂ ρ ⊆ BohrSet S₁ ρ :=
  fun _ hx => mem_bohrSet.mpr fun ξ hξ => mem_bohrSet.mp hx ξ (hS hξ)

lemma bogolyubov_bohrSet {P : ℕ} [NeZero P] (hP : Nat.Prime P)
    (A : Finset (ZMod P)) {α : ℝ} (hα : 0 < α) (hA : α * (P : ℝ) ≤ (A.card : ℝ)) :
    ∃ R : Finset (ZMod P), (R.card : ℝ) ≤ 1 / α ^ 2 ∧ BohrSet R (1 / 4) ⊆ 2 • A - 2 • A := by
  classical
  obtain ⟨R, hRcard, hRcov⟩ :=
    Conjectures.Goldbach.Bogolyubov1939BohrSetIn4FoldSumset P hP A α hα hA
  refine ⟨R, hRcard, fun x hx => ?_⟩
  have hcos : ∀ r ∈ R, 0 ≤ Real.cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (P : ℝ)) := by
    intro r hr
    set t : ℝ := ((r * x).val : ℝ) / (P : ℝ)
    set u : ℝ := t - (round t : ℝ)
    have hu : |u| ≤ 1 / 4 := mem_bohrSet.mp hx r hr
    have hpi : 2 * Real.pi * u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [Real.pi_pos, (abs_le.mp hu).1], by nlinarith [Real.pi_pos, (abs_le.mp hu).2]⟩
    have hEq : 2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (P : ℝ) =
        2 * Real.pi * u + (round t : ℤ) * (2 * Real.pi) := by
      dsimp only [u, t]; ring
    rw [hEq, Real.cos_add_int_mul_two_pi]
    exact Real.cos_nonneg_of_mem_Icc hpi
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, hxeq⟩ := hRcov x hcos
  refine Finset.mem_sub.mpr ⟨a1 + a2, ?_, a3 + a4, ?_, by rw [hxeq]; abel⟩
  · rw [two_nsmul]; exact Finset.add_mem_add ha1 ha2
  · rw [two_nsmul]; exact Finset.add_mem_add ha3 ha4

lemma pluennecke_ruzsa_finset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hdbl : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) (m n : ℕ) :
    ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * (A.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m n
  have hprR : ((m • A - n • A).card : ℝ) ≤
      (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A + A).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hdbl
  have hpow : (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) ≤ K ^ (m + n) :=
    pow_le_pow_left₀ (by positivity) hdiv (m + n)
  exact hprR.trans (mul_le_mul_of_nonneg_right hpow hApos.le)

lemma nsmul_mem_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {a : G} (ha : a ∈ A) : ∀ n : ℕ, n • a ∈ n • A
  | 0 => by simp
  | k + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_mem_add (nsmul_mem_nsmul ha k) ha

lemma nsmul_add_nsmul_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (k : ℕ) : ∀ r : ℕ, k • A + r • A ⊆ (k + r) • A
  | 0 => by simp
  | r + 1 => by
    intro x hx
    rw [succ_nsmul, ← add_assoc] at hx
    rcases Finset.mem_add.mp hx with ⟨u, hu, a, ha, rfl⟩
    rw [← Nat.add_assoc, succ_nsmul]
    exact Finset.add_mem_add (nsmul_add_nsmul_subset A k r hu) ha

lemma nsmul_sub_nsmul_mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {k m : ℕ} (hkm : k ≤ m) :
    k • A - k • A ⊆ m • A - m • A := by
  obtain ⟨a₀, ha₀⟩ := hA
  intro x hx
  rcases Finset.mem_sub.mp hx with ⟨u, hu, v, hv, rfl⟩
  have hmk : k + (m - k) = m := Nat.add_sub_of_le hkm
  have hu' : u + (m - k) • a₀ ∈ m • A := by
    have h := nsmul_add_nsmul_subset A k (m - k) (Finset.add_mem_add hu (nsmul_mem_nsmul ha₀ (m - k)))
    rwa [hmk] at h
  have hv' : v + (m - k) • a₀ ∈ m • A := by
    have h := nsmul_add_nsmul_subset A k (m - k) (Finset.add_mem_add hv (nsmul_mem_nsmul ha₀ (m - k)))
    rwa [hmk] at h
  exact Finset.mem_sub.mpr ⟨u + (m - k) • a₀, hu', v + (m - k) • a₀, hv', by abel⟩

lemma nsmul_sub_add_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (a b c d : ℕ) :
    (a • A - b • A) + (c • A - d • A) ⊆ (a + c) • A - (b + d) • A := by
  intro x hx
  rcases Finset.mem_add.mp hx with ⟨p, hp, q, hq, rfl⟩
  rcases Finset.mem_sub.mp hp with ⟨u1, hu1, v1, hv1, rfl⟩
  rcases Finset.mem_sub.mp hq with ⟨u2, hu2, v2, hv2, rfl⟩
  exact Finset.mem_sub.mpr ⟨u1 + u2, nsmul_add_nsmul_subset A a c (Finset.add_mem_add hu1 hu2),
    v1 + v2, nsmul_add_nsmul_subset A b d (Finset.add_mem_add hv1 hv2), by abel⟩

lemma nsmul_sub_sub_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (a b c d : ℕ) :
    (a • A - b • A) - (c • A - d • A) ⊆ (a + d) • A - (b + c) • A := by
  intro x hx
  rcases Finset.mem_sub.mp hx with ⟨p, hp, q, hq, rfl⟩
  rcases Finset.mem_sub.mp hp with ⟨u1, hu1, v1, hv1, rfl⟩
  rcases Finset.mem_sub.mp hq with ⟨u2, hu2, v2, hv2, rfl⟩
  exact Finset.mem_sub.mpr ⟨u1 + v2, nsmul_add_nsmul_subset A a d (Finset.add_mem_add hu1 hv2),
    v1 + u2, nsmul_add_nsmul_subset A b c (Finset.add_mem_add hv1 hu2), by abel⟩

lemma image_nsmul_addHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (φ : G →+ H) (A : Finset G) :
    ∀ n : ℕ, (n • A).image φ = n • (A.image φ)
  | 0 => by ext y; simp [Finset.mem_zero]
  | k + 1 => by
    rw [succ_nsmul, succ_nsmul, ← image_nsmul_addHom φ A k]
    ext y; simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, a, ha, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, φ a, ⟨a, ha, rfl⟩, (map_add φ u a).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨u + a, ⟨u, hu, a, ha, rfl⟩, map_add φ u a⟩

lemma image_nsmul_sub_addHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (φ : G →+ H) (A : Finset G) (m n : ℕ) :
    (m • A - n • A).image φ = m • (A.image φ) - n • (A.image φ) := by
  rw [← image_nsmul_addHom φ A m, ← image_nsmul_addHom φ A n]
  ext y; simp only [Finset.mem_image, Finset.mem_sub]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨φ u, ⟨u, hu, rfl⟩, φ v, ⟨v, hv, rfl⟩, (map_sub φ u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u - v, ⟨u, hu, v, hv, rfl⟩, map_sub φ u v⟩

lemma mem_nsmul_eq_sum_fin {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} : ∀ {n : ℕ} {x : G}, x ∈ n • A →
      ∃ f : Fin n → G, (∀ i, f i ∈ A) ∧ x = ∑ i : Fin n, f i
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hx]⟩
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx
    rcases Finset.mem_add.mp hx with ⟨u, hu, a, ha, rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_nsmul_eq_sum_fin hu
    refine ⟨Fin.snoc f a, fun i => Fin.lastCases (by simpa using ha) (fun j => by simpa using hf j) i, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp [Fin.snoc]

lemma bsg_graph_step (δ : ℝ) (hδ : 0 < δ) :
    ∃ (α₁ K₁ : ℝ), 0 < α₁ ∧ 1 ≤ K₁ ∧
      ∀ (P : ℕ) [NeZero P] (H : Finset (ZMod P)) (ξ : ZMod P → ZMod P),
        δ ≤ 1 →
        (δ ^ 8 / 2) * (P : ℝ) ≤ (H.card : ℝ) →
        (δ ^ 32 / 16) * (P : ℝ) ^ 3 ≤ (graphAddEnergy H ξ : ℝ) →
        ∃ H₁ : Finset (ZMod P), H₁ ⊆ H ∧
          α₁ * (P : ℝ) ≤ (H₁.card : ℝ) ∧
          (((H₁.image (fun h => (h, ξ h)) + H₁.image (fun h => (h, ξ h))).card : ℝ)) ≤
            K₁ * ((H₁.image (fun h => (h, ξ h))).card : ℝ) := by
  classical
  obtain ⟨c1, C1, C2, C3, hc1, hC1, hC2, hC3, hbsg⟩ :=
    Conjectures.Goldbach.BalogSzemeredi1994Gowers1998AdditiveEnergyStructure
  set δ₁ : ℝ := min δ 1
  have hδ₁0 : 0 < δ₁ := lt_min hδ zero_lt_one
  have hδ₁1 : δ₁ ≤ 1 := min_le_right δ 1
  set K₀ : ℝ := 64 / δ₁ ^ 32
  have hK₀1 : 1 ≤ K₀ := (one_le_div (by positivity)).mpr (by
    calc δ₁ ^ 32 ≤ 1 ^ 32 := pow_le_pow_left₀ hδ₁0.le hδ₁1 32
      _ ≤ 64 := by norm_num)
  set α₁ : ℝ := c1 * K₀ ^ (-C1) * (δ₁ ^ 8 / 2)
  set K₁ : ℝ := max 1 (C2 * K₀ ^ C3)
  refine ⟨α₁, K₁, by positivity, le_max_left _ _, ?_⟩
  intro P _ H ξ hδ_le_1 hH hE
  have hPpos : 0 < P := NeZero.pos P
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  have hH_le_P : (H.card : ℝ) ≤ (P : ℝ) := by
    have : H.card ≤ (Finset.univ : Finset (ZMod P)).card := Finset.card_le_univ H
    rw [Finset.card_univ, ZMod.card P] at this; exact_mod_cast this
  have hδ₁_eq : δ₁ = δ := min_eq_left hδ_le_1
  let ι : ZMod P → ℤ := fun h => (h.val : ℤ) + 4 * (P : ℤ) * ((ξ h).val : ℤ)
  have hι_inj : Function.Injective ι := fun h₁ h₂ hEq => by
    dsimp only [ι] at hEq
    have hv1 : h₁.val < P := ZMod.val_lt h₁
    have hv2 : h₂.val < P := ZMod.val_lt h₂
    have hmod := congrArg (· % (4 * (P : ℤ))) hEq
    have hm1 : ((h₁.val : ℤ) + 4 * (P : ℤ) * ((ξ h₁).val : ℤ)) % (4 * (P : ℤ)) = (h₁.val : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hm2 : ((h₂.val : ℤ) + 4 * (P : ℤ) * ((ξ h₂).val : ℤ)) % (4 * (P : ℤ)) = (h₂.val : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm1, hm2] at hmod
    exact ZMod.val_injective P (by exact_mod_cast hmod)
  set A : Finset ℤ := H.image ι
  have hAcard : A.card = H.card := Finset.card_image_of_injective H hι_inj
  have hAne : A.Nonempty := Finset.card_pos.mp (by
    rw [hAcard]; exact_mod_cast (lt_of_lt_of_le (by positivity) hH : (0 : ℝ) < (H.card : ℝ)))
  let EZ : ℕ := (((A.product A).product (A.product A)).filter fun q =>
    q.1.1 + q.1.2 = q.2.1 + q.2.2).card
  have hEZ_ge : (graphAddEnergy H ξ : ℝ) ≤ 4 * (EZ : ℝ) := by
    let N : ZMod P × ZMod P → ℕ := fun s =>
      ((H ×ˢ H).filter fun q => q.1 + q.2 = s.1 ∧ ξ q.1 + ξ q.2 = s.2).card
    let M : ℤ → ℕ := fun t => ((A ×ˢ A).filter fun q => q.1 + q.2 = t).card
    have hG_eq : graphAddEnergy H ξ = ∑ s : ZMod P × ZMod P, (N s) ^ 2 := by
      have hsq : ∀ s : ZMod P × ZMod P, (N s) ^ 2 =
          (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun q =>
            (q.1.1 + q.1.2, ξ q.1.1 + ξ q.1.2) = s ∧ (q.2.1 + q.2.2, ξ q.2.1 + ξ q.2.2) = s).card := fun s => by
        dsimp only [N]; rw [sq, ← Finset.card_product]
        congr 1; ext q; simp [Finset.mem_product, Finset.mem_filter, Prod.ext_iff, and_assoc, and_left_comm]
      simp_rw [hsq]
      unfold graphAddEnergy
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun q : (ZMod P × ZMod P) × (ZMod P × ZMod P) => (q.1.1 + q.1.2, ξ q.1.1 + ξ q.1.2))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ => congrArg Finset.card ?_
      ext q; simp only [Finset.mem_filter, Prod.ext_iff]; constructor
      · rintro ⟨⟨hq, h12, h34⟩, h1, h2⟩; exact ⟨hq, ⟨h1, h2⟩, ⟨h12.symm.trans h1, h34.symm.trans h2⟩⟩
      · rintro ⟨hq, ⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨hq, h1.trans h3.symm, h2.trans h4.symm⟩, h1, h2⟩
    have hEZ_eq : EZ = ∑ t ∈ A + A, (M t) ^ 2 := by
      have hsq : ∀ t : ℤ, (M t) ^ 2 =
          (((A.product A).product (A.product A)).filter fun q =>
            q.1.1 + q.1.2 = t ∧ q.2.1 + q.2.2 = t).card := fun t => by
        dsimp only [M]; rw [sq, ← Finset.card_product]
        congr 1; ext q; simp [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter, and_assoc, and_left_comm]
      simp_rw [hsq]
      dsimp only [EZ]
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 + q.1.2) (t := A + A)
        (fun q hq => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq
          exact Finset.add_mem_add hq.1.1.1 hq.1.1.2)]
      refine Finset.sum_congr rfl fun t _ => congrArg Finset.card ?_
      ext q; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hq, heq⟩, h1⟩; exact ⟨hq, h1, heq.symm.trans h1⟩
      · rintro ⟨hq, h1, h2⟩; exact ⟨⟨hq, h1.trans h2.symm⟩, h1⟩
    let T : (ZMod P × ZMod P) × (Bool × Bool) → ℤ := fun p =>
      (p.1.1.val : ℤ) + (if p.2.1 then (P : ℤ) else 0) +
        4 * (P : ℤ) * ((p.1.2.val : ℤ) + (if p.2.2 then (P : ℤ) else 0))
    have hT_inj : Function.Injective T := fun p₁ p₂ hEq => by
      rcases p₁ with ⟨⟨s1, s2⟩, ⟨b1, c1⟩⟩; rcases p₂ with ⟨⟨t1, t2⟩, ⟨b2, c2⟩⟩
      dsimp only [T] at hEq
      have hs1 : s1.val < P := ZMod.val_lt s1; have ht1 : t1.val < P := ZMod.val_lt t1
      have hs2 : s2.val < P := ZMod.val_lt s2; have ht2 : t2.val < P := ZMod.val_lt t2
      set x1 : ℤ := (s1.val : ℤ) + if b1 then (P : ℤ) else 0
      set x2 : ℤ := (t1.val : ℤ) + if b2 then (P : ℤ) else 0
      set y1 : ℤ := (s2.val : ℤ) + if c1 then (P : ℤ) else 0
      set y2 : ℤ := (t2.val : ℤ) + if c2 then (P : ℤ) else 0
      have hx1 : 0 ≤ x1 ∧ x1 < 4 * (P : ℤ) := by dsimp [x1]; split_ifs <;> omega
      have hx2 : 0 ≤ x2 ∧ x2 < 4 * (P : ℤ) := by dsimp [x2]; split_ifs <;> omega
      have hmod := congrArg (· % (4 * (P : ℤ))) hEq
      rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hx1.1 hx1.2, Int.emod_eq_of_lt hx2.1 hx2.2] at hmod
      have hy : y1 = y2 := by nlinarith
      have hpair_inj : ∀ {u1 u2 : ZMod P} {b1 b2 : Bool},
          (u1.val : ℤ) + (if b1 then (P : ℤ) else 0) = (u2.val : ℤ) + (if b2 then (P : ℤ) else 0) →
          u1 = u2 ∧ b1 = b2 := fun {u1 u2 b1 b2} h => by
        have hu1 : u1.val < P := ZMod.val_lt u1; have hu2 : u2.val < P := ZMod.val_lt u2
        cases b1 <;> cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h; exact ⟨ZMod.val_injective P (by omega), rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h; omega
        · simp only [↓reduceIte] at h; exact ⟨ZMod.val_injective P (by omega), rfl⟩
      have hxb := hpair_inj hmod
      have hyc := hpair_inj hy
      simp [hxb.1, hxb.2, hyc.1, hyc.2]
    have hN_le : ∀ s : ZMod P × ZMod P, (N s : ℝ) ≤ ∑ b : Bool × Bool, (M (T (s, b)) : ℝ) := fun s => by
      exact_mod_cast (show N s ≤ ∑ b : Bool × Bool, M (T (s, b)) by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := (H ×ˢ H).filter fun q => q.1 + q.2 = s.1 ∧ ξ q.1 + ξ q.2 = s.2)
          (t := (Finset.univ : Finset (Bool × Bool)))
          (f := fun q : ZMod P × ZMod P => (decide (P ≤ q.1.val + q.2.val), decide (P ≤ (ξ q.1).val + (ξ q.2).val)))
          (fun _ _ => Finset.mem_univ _)
        dsimp only [N]; rw [hpart]
        refine Finset.sum_le_sum fun b _ => ?_
        refine Finset.card_le_card_of_injOn (fun q => (ι q.1, ι q.2)) ?_ (fun q₁ _ q₂ _ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (hι_inj h.1) (hι_inj h.2))
        intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨⟨Finset.mem_image_of_mem ι hq.1.1.1, Finset.mem_image_of_mem ι hq.1.1.2⟩, ?_⟩
        have hv : ∀ u v : ZMod P, ((u.val : ℤ) + (v.val : ℤ)) =
            ((u + v).val : ℤ) + (if decide (P ≤ u.val + v.val) then (P : ℤ) else 0) := fun u v => by
          have hu := ZMod.val_lt u; have hv' := ZMod.val_lt v
          rw [ZMod.val_add]
          by_cases hle : P ≤ u.val + v.val
          · simp only [hle, decide_true, ↓reduceIte]
            have hmod : (u.val + v.val) % P = u.val + v.val - P := by
              rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
            omega
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hb1 : decide (P ≤ q.1.val + q.2.val) = b.1 := (Prod.ext_iff.mp hq.2).1
        have hb2 : decide (P ≤ (ξ q.1).val + (ξ q.2).val) = b.2 := (Prod.ext_iff.mp hq.2).2
        have h1 := hv q.1 q.2; rw [hq.1.2.1, hb1] at h1
        have h2 := hv (ξ q.1) (ξ q.2); rw [hq.1.2.2, hb2] at h2
        dsimp only [ι, T]; linear_combination h1 + 4 * (P : ℤ) * h2)
    have hN2_le : ∀ s : ZMod P × ZMod P, (N s : ℝ) ^ 2 ≤ 4 * ∑ b : Bool × Bool, (M (T (s, b)) : ℝ) ^ 2 := fun s => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool × Bool))
        (fun _ => (1 : ℝ)) (fun b => (M (T (s, b)) : ℝ))
      have h4 : (∑ _b : Bool × Bool, (1 : ℝ) ^ 2) = 4 := by simp
      rw [h4] at hcs
      calc (N s : ℝ) ^ 2 ≤ (∑ b : Bool × Bool, (M (T (s, b)) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hN_le s) 2
        _ ≤ 4 * ∑ b : Bool × Bool, (M (T (s, b)) : ℝ) ^ 2 := by simpa using hcs
    have hM0 : ∀ t : ℤ, t ∉ A + A → M t = 0 := fun t ht => Finset.card_eq_zero.mpr (by
      rw [Finset.filter_eq_empty_iff]; intro q hq heq
      rw [Finset.mem_product] at hq; exact ht (heq ▸ Finset.add_mem_add hq.1 hq.2))
    rw [hG_eq, hEZ_eq]; push_cast
    calc ∑ s : ZMod P × ZMod P, (N s : ℝ) ^ 2
        ≤ ∑ s : ZMod P × ZMod P, 4 * ∑ b : Bool × Bool, (M (T (s, b)) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun s _ => hN2_le s
      _ = 4 * ∑ p : (ZMod P × ZMod P) × (Bool × Bool), (M (T p) : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_product']
          rfl
      _ = 4 * ∑ t ∈ Finset.univ.image T, (M t : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h => hT_inj h)]
      _ ≤ 4 * ∑ t ∈ (Finset.univ.image T) ∪ (A + A), (M t : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ => sq_nonneg _) (by norm_num)
      _ = 4 * ∑ t ∈ A + A, (M t : ℝ) ^ 2 := by
          refine congrArg (4 * ·) (Finset.sum_subset Finset.subset_union_right fun t _ ht => ?_).symm
          simp [hM0 t ht]
  have hE_bsg : ((A.card : ℝ) ^ 3) / K₀ ≤ (EZ : ℝ) := by
    rw [hAcard, show K₀ = 64 / δ ^ 32 by dsimp [K₀]; rw [hδ₁_eq]]
    have h1 : (δ ^ 32 / 64) * (P : ℝ) ^ 3 ≤ (EZ : ℝ) := by linarith
    calc (H.card : ℝ) ^ 3 / (64 / δ ^ 32) = (δ ^ 32 / 64) * (H.card : ℝ) ^ 3 := by
          field_simp [hδ.ne']
      _ ≤ (δ ^ 32 / 64) * (P : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le_P 3) (by positivity)
      _ ≤ (EZ : ℝ) := h1
  obtain ⟨A', hA'sub, hA'card, hA'dbl⟩ := hbsg A hAne K₀ hK₀1 (by
    have hfilt : (@Finset.filter _ (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
        (fun _ => Classical.propDecidable _) ((A.product A).product (A.product A))).card = EZ := by
      dsimp only [EZ]; congr 1; ext q; simp only [Finset.mem_filter]
    rw [hfilt]; exact hE_bsg)
  set H₁ : Finset (ZMod P) := H.filter fun h => ι h ∈ A'
  have hH₁_img : H₁.image ι = A' := by
    ext z; simp only [H₁, Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨h, ⟨_, hz⟩, rfl⟩; exact hz
    · intro hz
      rcases Finset.mem_image.mp (hA'sub hz) with ⟨h, hh, rfl⟩
      exact ⟨h, ⟨hh, hz⟩, rfl⟩
  have hH₁_card : H₁.card = A'.card := by
    rw [← hH₁_img, Finset.card_image_of_injective H₁ hι_inj]
  have hΓ₁_card : (H₁.image (fun h => (h, ξ h))).card = A'.card := by
    rw [← hH₁_card]
    exact Finset.card_image_of_injective H₁ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.1)
  refine ⟨H₁, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [hH₁_card]
    have hH' : (δ₁ ^ 8 / 2) * (P : ℝ) ≤ (A.card : ℝ) := by rw [hAcard, hδ₁_eq]; exact hH
    have hmul := mul_le_mul_of_nonneg_left hH' (show 0 ≤ c1 * K₀ ^ (-C1) by positivity)
    dsimp only [α₁]; linarith
  · let proj : ℤ → ZMod P × ZMod P := fun t =>
      (((t % (4 * (P : ℤ))) : ZMod P), ((t / (4 * (P : ℤ))) : ZMod P))
    have hproj_sub : H₁.image (fun h => (h, ξ h)) + H₁.image (fun h => (h, ξ h)) ⊆
        ((A'.product A').image (fun x : ℤ × ℤ => x.1 + x.2)).image proj := by
      intro p hp
      rcases Finset.mem_add.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      rcases Finset.mem_image.mp hp₁ with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨h₂, hh₂, rfl⟩
      refine Finset.mem_image.mpr ⟨ι h₁ + ι h₂, Finset.mem_image.mpr ⟨(ι h₁, ι h₂),
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hh₁).2, (Finset.mem_filter.mp hh₂).2⟩, rfl⟩, ?_⟩
      have hv1 := ZMod.val_lt h₁; have hv2 := ZMod.val_lt h₂
      have hsum : ι h₁ + ι h₂ = ((h₁.val : ℤ) + (h₂.val : ℤ)) +
          4 * (P : ℤ) * (((ξ h₁).val : ℤ) + ((ξ h₂).val : ℤ)) := by dsimp [ι]; ring
      have hmod : (ι h₁ + ι h₂) % (4 * (P : ℤ)) = (h₁.val : ℤ) + (h₂.val : ℤ) := by
        rw [hsum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv : (ι h₁ + ι h₂) / (4 * (P : ℤ)) = ((ξ h₁).val : ℤ) + ((ξ h₂).val : ℤ) := by
        rw [hsum, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      dsimp only [proj]; rw [hmod, hdiv]
      ext <;> simp
    have hcard_le : ((H₁.image (fun h => (h, ξ h)) + H₁.image (fun h => (h, ξ h))).card : ℝ) ≤
        (((A'.product A').image (fun x : ℤ × ℤ => x.1 + x.2)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hproj_sub).trans Finset.card_image_le
    have himg_eq :
        (@Finset.image (ℤ × ℤ) ℤ Int.instDecidableEq (fun x => x.1 + x.2) (A'.product A')).card =
        (@Finset.image (ℤ × ℤ) ℤ (fun a b => Classical.propDecidable (a = b)) (fun x => x.1 + x.2) (A'.product A')).card := by
      congr 1; ext z; simp only [Finset.mem_image]
    rw [hΓ₁_card]
    have hcard_le' : ((H₁.image (fun h => (h, ξ h)) + H₁.image (fun h => (h, ξ h))).card : ℝ) ≤
        ((@Finset.image (ℤ × ℤ) ℤ (fun a b => Classical.propDecidable (a = b)) (fun x => x.1 + x.2) (A'.product A')).card : ℝ) := by
      rw [← himg_eq]; exact hcard_le
    exact hcard_le'.trans (hA'dbl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))

end

end MrtTt2018
