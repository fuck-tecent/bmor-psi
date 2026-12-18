import Conjectures.MathEncyclopedia.BerkovichOuterOrder.TwoGroupB

/-!
# Two-Groups: Section 7.2 (`correction`, `corrected`, `full`) and Theorem B (`berkovich_two`)

Original formalization of Section 7.2 and Theorem B of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (`arXiv:2611.29482`).
-/

namespace BerkovichOuterOrder

open scoped BigOperators

section Section7Part2

/-! ### Characteristic-2 Linear Endomorphism & Unipotent Jordan Block Helpers -/

lemma char2_add_self {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp

lemma char2_neg_eq {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (char2_add_self x)

lemma char2_sub_eq_add {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

lemma char2_pow_two_sub_id {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (f : Module.End (ZMod 2) M) :
    ∀ a : ℕ, (f - 1) ^ (2 ^ a) = f ^ (2 ^ a) - 1 := by
  intro a; induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih, pow_mul]
    ext x
    change ((f ^ 2 ^ a - 1 : Module.End (ZMod 2) M) ((f ^ 2 ^ a - 1 : Module.End (ZMod 2) M) x)) =
      ((f ^ 2 ^ a) ^ 2 - 1 : Module.End (ZMod 2) M) x
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, sq, Module.End.mul_apply]
    rw [char2_sub_eq_add, char2_sub_eq_add, char2_sub_eq_add, char2_sub_eq_add]
    calc (f ^ 2 ^ a) ((f ^ 2 ^ a) x) + (f ^ 2 ^ a) x + ((f ^ 2 ^ a) x + x)
        = (f ^ 2 ^ a) ((f ^ 2 ^ a) x) + ((f ^ 2 ^ a) x + (f ^ 2 ^ a) x) + x := by abel
      _ = (f ^ 2 ^ a) ((f ^ 2 ^ a) x) + x := by rw [char2_add_self, add_zero]

lemma char2_geom_sum_eq_pow_sub_id {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (f : Module.End (ZMod 2) M) :
    ∀ a : ℕ, (∑ i ∈ Finset.range (2 ^ a), f ^ i) = (f - 1) ^ (2 ^ a - 1) := by
  intro a; induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ, mul_two]
    have hsum : ∑ i ∈ Finset.range (2 ^ (a + 1)), f ^ i =
        (f ^ (2 ^ a) + 1) * ∑ i ∈ Finset.range (2 ^ a), f ^ i := by
      rw [hsplit, Finset.sum_range_add]
      have hshift : ∑ i ∈ Finset.range (2 ^ a), f ^ (2 ^ a + i) =
          f ^ (2 ^ a) * ∑ i ∈ Finset.range (2 ^ a), f ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => pow_add f _ _
      rw [hshift, add_mul, one_mul, add_comm]
    have hplus_eq_sub : f ^ (2 ^ a) + 1 = f ^ (2 ^ a) - 1 := by
      ext x; simp [char2_sub_eq_add]
    have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    rw [hsum, hplus_eq_sub, ← char2_pow_two_sub_id f a, ih, ← pow_add]
    congr 1; omega

/-- Single unipotent Jordan block dimension lemmas for a nilpotent endomorphism `X` with `dim ker X = 1`. -/
lemma jordan_block_dims {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    (X : Module.End (ZMod 2) M) (K : ℕ)
    (hker1 : Module.finrank (ZMod 2) (LinearMap.ker X) = 1)
    (hnil : X ^ K = 0) :
    let n := Module.finrank (ZMod 2) M
    (∀ i : ℕ, i ≤ n → Module.finrank (ZMod 2) (LinearMap.range (X ^ i)) = n - i) ∧
    n ≤ K ∧
    X ^ n = 0 ∧
    (3 ≤ n → LinearMap.ker (X ^ 2) ≤ LinearMap.range X) ∧
    (n = K → 1 ≤ K → LinearMap.ker (X ^ (K - 1)) = LinearMap.range X) := by
  classical
  intro n
  have hker_le_of_ne_bot : ∀ A : Submodule (ZMod 2) M, (∀ a ∈ A, X a ∈ A) → A ≠ ⊥ →
      LinearMap.ker X ≤ A := by
    intro A hAinv hAne
    obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
    let Sset : Finset ℕ := (Finset.range (K + 1)).filter (fun d => (X ^ d) a ≠ 0)
    have h0mem : 0 ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ha0⟩
    obtain ⟨d, hdmem, hdmax⟩ := Finset.exists_max_image Sset id ⟨0, h0mem⟩
    have hd_ne : (X ^ d) a ≠ 0 := (Finset.mem_filter.mp hdmem).2
    have hd_lt : d < K := by
      have hle : d < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hdmem).1
      by_contra hge
      have heq : d = K := by omega
      rw [heq, hnil] at hd_ne; exact hd_ne rfl
    have hpowA : ∀ r : ℕ, (X ^ r) a ∈ A := fun r => by
      induction r with
      | zero => simpa using haA
      | succ r ih => rw [pow_succ']; exact hAinv _ ih
    have hXd_ker : (X ^ d) a ∈ LinearMap.ker X := by
      change X ((X ^ d) a) = 0
      rw [← Module.End.mul_apply, ← pow_succ']
      by_contra hne
      have hmem1 : d + 1 ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle1 : id (d + 1) ≤ id d := hdmax (d + 1) hmem1
      dsimp only [id] at hle1; omega
    have hspan_eq : Submodule.span (ZMod 2) {(X ^ d) a} = LinearMap.ker X :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hXd_ker)
        (by rw [hker1, finrank_span_singleton hd_ne])
    rw [← hspan_eq, Submodule.span_singleton_le_iff_mem]
    exact hpowA d
  have hdims : ∀ i : ℕ, i ≤ n → Module.finrank (ZMod 2) (LinearMap.range (X ^ i)) = n - i := by
    intro i; induction i with
    | zero =>
      intro _; rw [pow_zero, LinearMap.range_eq_top.mpr (fun m => ⟨m, rfl⟩), finrank_top]; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hne_bot : LinearMap.range (X ^ i) ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hprev; omega
      have hinv : ∀ a ∈ LinearMap.range (X ^ i), X a ∈ LinearMap.range (X ^ i) := by
        rintro _ ⟨m, rfl⟩; refine ⟨X m, ?_⟩
        change (X ^ i) (X m) = X ((X ^ i) m)
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
      have hker_le : LinearMap.ker X ≤ LinearMap.range (X ^ i) := hker_le_of_ne_bot _ hinv hne_bot
      let Xres : LinearMap.range (X ^ i) →ₗ[ZMod 2] M := X.comp (LinearMap.range (X ^ i)).subtype
      have hrange : LinearMap.range Xres = LinearMap.range (X ^ (i + 1)) := by
        ext m; constructor
        · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨x, by rw [pow_succ']; rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨⟨(X ^ i) x, ⟨x, rfl⟩⟩, by rw [pow_succ']; rfl⟩
      have hker_res : Module.finrank (ZMod 2) (LinearMap.ker Xres) = 1 := by
        let e : LinearMap.ker Xres ≃ₗ[ZMod 2] LinearMap.ker X :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, hker1]
      have hrn := LinearMap.finrank_range_add_finrank_ker Xres
      rw [hrange, hker_res, hprev] at hrn; omega
  have hn_le_K : n ≤ K := by
    by_contra hgt
    have h1 := hdims K (by omega)
    rw [hnil, LinearMap.range_zero, finrank_bot] at h1; omega
  have hXn0 : X ^ n = 0 := by
    have h1 := hdims n le_rfl
    rw [Nat.sub_self] at h1
    have hbot : LinearMap.range (X ^ n) = ⊥ :=
      (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, h1])).symm
    ext m; have : (X ^ n) m ∈ (⊥ : Submodule (ZMod 2) M) := hbot ▸ ⟨m, rfl⟩; exact this
  have hker2 : 3 ≤ n → LinearMap.ker (X ^ 2) ≤ LinearMap.range X := by
    intro hn3
    have hle1 : LinearMap.range (X ^ (n - 2)) ≤ LinearMap.ker (X ^ 2) := by
      rintro _ ⟨m, rfl⟩
      change (X ^ 2) ((X ^ (n - 2)) m) = 0
      rw [← Module.End.mul_apply, ← pow_add, show 2 + (n - 2) = n by omega, hXn0]; rfl
    have hdim_ker2 : Module.finrank (ZMod 2) (LinearMap.ker (X ^ 2)) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (X ^ 2)
      rw [hdims 2 (by omega)] at hrn; omega
    have hdim_sub : Module.finrank (ZMod 2) (LinearMap.range (X ^ (n - 2))) = 2 := by
      rw [hdims (n - 2) (by omega)]; omega
    have heq : LinearMap.range (X ^ (n - 2)) = LinearMap.ker (X ^ 2) :=
      Submodule.eq_of_le_of_finrank_eq hle1 (by omega)
    rw [← heq]
    rintro _ ⟨m, rfl⟩
    refine ⟨(X ^ (n - 3)) m, ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ', show (n - 3) + 1 = n - 2 by omega]
  have hker_top : n = K → 1 ≤ K → LinearMap.ker (X ^ (K - 1)) = LinearMap.range X := by
    intro hnK hK1
    have hle : LinearMap.range X ≤ LinearMap.ker (X ^ (K - 1)) := by
      rintro _ ⟨m, rfl⟩
      change (X ^ (K - 1)) (X m) = 0
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hK1, hnil]; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker (X ^ (K - 1))
    rw [hdims (K - 1) (by omega)] at hrn
    have hdimX := hdims 1 (by omega)
    rw [pow_one] at hdimX
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  exact ⟨hdims, hn_le_K, hXn0, hker2, hker_top⟩

/-! ### Lemma 7.6 (`correction`) -/

/-- Lemma 7.6: Given `G = Q_{2m}` or `SD_{2m}` (`m = 2^j ≥ 8`) and `b ∈ P` of order 4
    centralized by `E` and `p₀` and inverted by `h`, every character `λ : G → ZMod 2`
    admits a multiplicative derivation `f : G → ⟨b⟩` matching `λ` mod `⟨b^2⟩` with `f(u) = 1`. -/
lemma lemma_correction {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P)
    (j k l : ℕ) (hj3 : 3 ≤ j)
    (r t : P ⧸ S.E) (hr_ord : orderOf r = 2 ^ j)
    (ht_notR : t ∉ Subgroup.zpowers r)
    (hG_cov : ∀ g : P ⧸ S.E, g ∈ Subgroup.zpowers r ∨ t⁻¹ * g ∈ Subgroup.zpowers r)
    (ht_act : t⁻¹ * r * t = r ^ k) (ht_sq : t ^ 2 = r ^ l)
    (hkl : (k = 2 ^ j - 1 ∧ l = 2 ^ j / 2) ∨ (k = 2 ^ j / 2 - 1 ∧ l = 0))
    (p₀ h b : P) (hp₀_mk : (p₀ : P ⧸ S.E) = r) (hh_mk : (h : P ⧸ S.E) = t)
    (hb_ord : orderOf b = 4) (hb_E : ∀ e ∈ S.E, e * b = b * e)
    (hb_p₀ : p₀⁻¹ * b * p₀ = b) (hb_h : h⁻¹ * b * h = b⁻¹)
    (lam : (P ⧸ S.E) → ZMod 2) (hlam_mul : ∀ g₁ g₂, lam (g₁ * g₂) = lam g₁ + lam g₂) :
    ∃ f : (P ⧸ S.E) → P,
      (∀ g, f g ∈ Subgroup.zpowers b) ∧
      f 1 = 1 ∧
      (∀ g₁ g₂, f (g₁ * g₂) = (qOut S.E g₂)⁻¹ * f g₁ * (qOut S.E g₂) * f g₂) ∧
      (∀ g, ∃ c : ℕ, f g = b ^ c ∧ (c : ZMod 2) = lam g) ∧
      f (r ^ (2 ^ j / 2)) = 1 := by
  classical
  let m := 2 ^ j
  have hm_ge8 : 8 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
  have hm_pos : 0 < m := by omega
  have h4_dvd_m : 4 ∣ m := by
    have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
    simpa [m] using this
  have h4_dvd_m2 : 4 ∣ m / 2 := by
    have h1 : m / 2 = 2 ^ (j - 1) := by
      have : m = 2 ^ (j - 1) * 2 := by dsimp only [m]; conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      rw [this, Nat.mul_div_cancel _ (by norm_num)]
    rw [h1]
    have : 2 ^ 2 ∣ 2 ^ (j - 1) := pow_dvd_pow 2 (by omega)
    simpa using this
  have h4_dvd_l : 4 ∣ l := by rcases hkl with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact h4_dvd_m2; exact dvd_zero 4
  have hk_zmod4 : (k : ZMod 4) = -1 := by
    have hm4 : (m : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff m 4).mpr h4_dvd_m
    have hm24 : ((m / 2 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff (m / 2) 4).mpr h4_dvd_m2
    rcases hkl with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have : (2 ^ j - 1 : ℕ) + 1 = m := by omega
      have hcast : (((2 ^ j - 1 : ℕ) + 1 : ℕ) : ZMod 4) = (m : ZMod 4) := congrArg Nat.cast this
      push_cast at hcast
      rw [hm4] at hcast; exact eq_neg_of_add_eq_zero_left hcast
    · have : (2 ^ j / 2 - 1 : ℕ) + 1 = m / 2 := by omega
      have hcast : (((2 ^ j / 2 - 1 : ℕ) + 1 : ℕ) : ZMod 4) = ((m / 2 : ℕ) : ZMod 4) := congrArg Nat.cast this
      push_cast at hcast
      rw [hm24] at hcast; exact eq_neg_of_add_eq_zero_left hcast
  have hl_zmod4 : (l : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff l 4).mpr h4_dvd_l
  -- Unique decomposition g = t^ε * r^i for ε : Fin 2, i : Fin m!
  have hr_red : ∀ z : ℤ, ∃ i : Fin m, r ^ z = r ^ i.1 := fun z => by
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
    refine ⟨⟨(z % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos z hmZ; have := Int.emod_nonneg z hmZ.ne'; omega⟩, ?_⟩
    have hdiv := Int.mul_ediv_add_emod z (m : ℤ)
    have hcast : ((z % (m : ℤ)).toNat : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hmZ.ne')
    have hrmz : r ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq hr_ord
    conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hrmz, one_zpow, one_mul, ← hcast, zpow_natCast]
  have hrep : ∀ g : P ⧸ S.E, ∃! ei : Fin 2 × Fin m, g = t ^ ei.1.1 * r ^ ei.2.1 := by
    intro g
    have hex : ∃ ei : Fin 2 × Fin m, g = t ^ ei.1.1 * r ^ ei.2.1 := by
      rcases hG_cov g with ⟨z, hz⟩ | ⟨z, hz⟩
      · obtain ⟨i, hi⟩ := hr_red z
        have hz' : r ^ z = g := hz
        exact ⟨(0, i), by rw [← hz', hi]; simp⟩
      · obtain ⟨i, hi⟩ := hr_red z
        refine ⟨(1, i), ?_⟩
        have hz' : r ^ z = t⁻¹ * g := hz
        calc g = t * (t⁻¹ * g) := by group
          _ = t ^ (1 : Fin 2).1 * r ^ i.1 := by rw [← hz', hi]; simp
    obtain ⟨ei, hei⟩ := hex
    refine ⟨ei, hei, ?_⟩
    rintro ⟨ε', i'⟩ h'
    have hε : ε' = ei.1 := by
      by_contra hne
      have hcases : (ε'.1 = 0 ∧ ei.1.1 = 1) ∨ (ε'.1 = 1 ∧ ei.1.1 = 0) := by
        have := ε'.2; have := ei.1.2; have : ε'.1 ≠ ei.1.1 := fun h => hne (Fin.ext h); omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, pow_zero, one_mul] at h'; rw [h1, pow_one] at hei
        have htR : t ∈ Subgroup.zpowers r := by
          have : t = r ^ i'.1 * (r ^ ei.2.1)⁻¹ := by rw [← h', hei]; group
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _)
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _))
        exact ht_notR htR
      · rw [h1, pow_one] at h'; rw [h0, pow_zero, one_mul] at hei
        have htR : t ∈ Subgroup.zpowers r := by
          have : t = r ^ ei.2.1 * (r ^ i'.1)⁻¹ := by rw [← hei, h']; group
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _)
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _))
        exact ht_notR htR
    subst hε
    have hr_eq : r ^ i'.1 = r ^ ei.2.1 := mul_left_cancel (a := t ^ ei.1.1) (h'.symm.trans hei)
    have hi : i' = ei.2 := by
      by_cases hle : i'.1 ≤ ei.2.1
      · have hsub : r ^ (ei.2.1 - i'.1) = 1 := mul_left_cancel (a := r ^ i'.1) (by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hr_eq.symm)
        have hdvd : m ∣ ei.2.1 - i'.1 := by have h0 := orderOf_dvd_of_pow_eq_one hsub; rw [hr_ord] at h0; exact h0
        have h0 : ei.2.1 - i'.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        exact Fin.ext (by omega)
      · have hsub : r ^ (i'.1 - ei.2.1) = 1 := mul_left_cancel (a := r ^ ei.2.1) (by
          rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one]; exact hr_eq)
        have hdvd : m ∣ i'.1 - ei.2.1 := by have h0 := orderOf_dvd_of_pow_eq_one hsub; rw [hr_ord] at h0; exact h0
        have h0 : i'.1 - ei.2.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        exact Fin.ext (by omega)
    exact Prod.ext rfl hi
  let epsOf : (P ⧸ S.E) → Fin 2 := fun g => (Classical.choose (hrep g).exists).1
  let idxOf : (P ⧸ S.E) → Fin m := fun g => (Classical.choose (hrep g).exists).2
  have hrep_eq : ∀ g : P ⧸ S.E, g = t ^ (epsOf g).1 * r ^ (idxOf g).1 :=
    fun g => Classical.choose_spec (hrep g).exists
  have hrep_uniq : ∀ (g : P ⧸ S.E) (ε : Fin 2) (i : Fin m), g = t ^ ε.1 * r ^ i.1 →
      epsOf g = ε ∧ idxOf g = i := fun g ε i h => by
    have hu := (hrep g).unique (Classical.choose_spec (hrep g).exists)
      (show g = t ^ (ε, i).1.1 * r ^ (ε, i).2.1 from h)
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨v, hv⟩ => by
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Define cOf : G → ZMod 4 and f g := b ^ (cOf g).val!
  let a : ZMod 4 := ((lam r).val : ZMod 4)
  let d : ZMod 4 := ((lam t).val : ZMod 4)
  let cOf : (P ⧸ S.E) → ZMod 4 := fun g =>
    (if (epsOf g).1 = 0 then (0 : ZMod 4) else d) + ((idxOf g).1 : ZMod 4) * a
  have hmod_zmod4 : ∀ n : ℕ, ((n % m : ℕ) : ZMod 4) = (n : ZMod 4) := fun n => by
    have hdiv := Nat.div_add_mod n m
    have hm4 : (m : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff m 4).mpr h4_dvd_m
    have hcast : (m : ZMod 4) * ((n / m : ℕ) : ZMod 4) + ((n % m : ℕ) : ZMod 4) = (n : ZMod 4) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hdiv]
    rw [hm4, zero_mul, zero_add] at hcast; exact hcast
  have hcOf_mul : ∀ g₁ g₂ : P ⧸ S.E,
      cOf (g₁ * g₂) = (if (epsOf g₂).1 = 0 then cOf g₁ else -cOf g₁) + cOf g₂ := by
    intro g₁ g₂
    have hg₁ : g₁ = t ^ (epsOf g₁).1 * r ^ (idxOf g₁).1 := hrep_eq g₁
    have hg₂ : g₂ = t ^ (epsOf g₂).1 * r ^ (idxOf g₂).1 := hrep_eq g₂
    have hr_mod : ∀ n : ℕ, r ^ n = r ^ (n % m) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, pow_eq_one_of_orderOf_eq hr_ord, one_pow, one_mul]
    rcases hfin2 (epsOf g₂) with hε₂ | hε₂
    · -- ε₂ = 0
      have hprod : g₁ * g₂ = t ^ (epsOf g₁).1 * r ^ (((idxOf g₁).1 + (idxOf g₂).1) % m) := by
        conv_lhs => rw [hg₁, hg₂, hε₂]
        simp only [Fin.val_zero, pow_zero, one_mul]
        rw [mul_assoc, ← pow_add, hr_mod]
      obtain ⟨hε, hi⟩ := hrep_uniq (g₁ * g₂) (epsOf g₁) ⟨((idxOf g₁).1 + (idxOf g₂).1) % m, Nat.mod_lt _ hm_pos⟩ hprod
      dsimp only [cOf]; rw [hε, hi, hε₂]
      simp only [Fin.val_zero, ↓reduceIte, hmod_zmod4, Nat.cast_add]; ring
    · -- ε₂ = 1
      have ht_ri : r ^ (idxOf g₁).1 * t = t * r ^ (k * (idxOf g₁).1) := by
        have h1 : t⁻¹ * r ^ (idxOf g₁).1 * t = r ^ (k * (idxOf g₁).1) := by
          rw [← conj_pow_eq, ht_act, ← pow_mul]
        calc r ^ (idxOf g₁).1 * t = t * (t⁻¹ * r ^ (idxOf g₁).1 * t) := by group
          _ = t * r ^ (k * (idxOf g₁).1) := by rw [h1]
      rcases hfin2 (epsOf g₁) with hε₁ | hε₁
      · -- ε₁ = 0, ε₂ = 1
        have hprod : g₁ * g₂ = t ^ (1 : Fin 2).1 * r ^ ((k * (idxOf g₁).1 + (idxOf g₂).1) % m) := by
          conv_lhs => rw [hg₁, hg₂, hε₁, hε₂]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
          calc r ^ (idxOf g₁).1 * (t * r ^ (idxOf g₂).1) = (r ^ (idxOf g₁).1 * t) * r ^ (idxOf g₂).1 := by group
            _ = t * r ^ (k * (idxOf g₁).1) * r ^ (idxOf g₂).1 := by rw [ht_ri]
            _ = t * r ^ (k * (idxOf g₁).1 + (idxOf g₂).1) := by rw [mul_assoc, ← pow_add]
            _ = t * r ^ ((k * (idxOf g₁).1 + (idxOf g₂).1) % m) := by rw [hr_mod]
        obtain ⟨hε, hi⟩ := hrep_uniq (g₁ * g₂) 1 ⟨(k * (idxOf g₁).1 + (idxOf g₂).1) % m, Nat.mod_lt _ hm_pos⟩ hprod
        dsimp only [cOf]; rw [hε, hi, hε₁, hε₂]
        simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Fin.val_zero, hmod_zmod4, Nat.cast_add, Nat.cast_mul,
          hk_zmod4]
        ring
      · -- ε₁ = 1, ε₂ = 1
        have hprod : g₁ * g₂ = t ^ (0 : Fin 2).1 * r ^ ((l + k * (idxOf g₁).1 + (idxOf g₂).1) % m) := by
          conv_lhs => rw [hg₁, hg₂, hε₁, hε₂]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
          calc t * r ^ (idxOf g₁).1 * (t * r ^ (idxOf g₂).1) = t * (r ^ (idxOf g₁).1 * t) * r ^ (idxOf g₂).1 := by group
            _ = t * (t * r ^ (k * (idxOf g₁).1)) * r ^ (idxOf g₂).1 := by rw [ht_ri]
            _ = t ^ 2 * r ^ (k * (idxOf g₁).1) * r ^ (idxOf g₂).1 := by rw [sq]; group
            _ = r ^ l * r ^ (k * (idxOf g₁).1) * r ^ (idxOf g₂).1 := by rw [ht_sq]
            _ = r ^ (l + k * (idxOf g₁).1 + (idxOf g₂).1) := by rw [← pow_add, ← pow_add]
            _ = r ^ ((l + k * (idxOf g₁).1 + (idxOf g₂).1) % m) := by rw [hr_mod]
        obtain ⟨hε, hi⟩ := hrep_uniq (g₁ * g₂) 0 ⟨(l + k * (idxOf g₁).1 + (idxOf g₂).1) % m, Nat.mod_lt _ hm_pos⟩ hprod
        dsimp only [cOf]; rw [hε, hi, hε₁, hε₂]
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, hmod_zmod4, Nat.cast_add, Nat.cast_mul,
          hk_zmod4, hl_zmod4]
        ring
  -- Check conjugation of b by qOut S.E g depends only on epsOf g!
  have hconj_b : ∀ (g : P ⧸ S.E) (c : ZMod 4),
      (qOut S.E g)⁻¹ * b ^ c.val * (qOut S.E g) = b ^ (if (epsOf g).1 = 0 then c else -c).val := by
    intro g c
    have hpow_zmod4 : ∀ n : ℤ, b ^ n = b ^ ((n : ZMod 4).val) := fun n => by
      have hb4 : b ^ (4 : ℤ) = 1 := by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; exact pow_eq_one_of_orderOf_eq hb_ord
      have hdvd : (4 : ℤ) ∣ n - ((n : ZMod 4).val : ℤ) := by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
      obtain ⟨q, hq⟩ := hdvd
      have hn : n = ((n : ZMod 4).val : ℤ) + 4 * q := by omega
      conv_lhs => rw [hn, zpow_add, zpow_mul, hb4, one_zpow, mul_one, zpow_natCast]
    have hconj1 : (qOut S.E g)⁻¹ * b * (qOut S.E g) = if (epsOf g).1 = 0 then b else b⁻¹ := by
      have hq : ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1 : P) : P ⧸ S.E) = ((qOut S.E g : P) : P ⧸ S.E) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, hh_mk, hp₀_mk, qOut_mk]
        exact (hrep_eq g).symm
      have he : (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g ∈ S.E := QuotientGroup.eq.mp hq
      have hrel : qOut S.E g = (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1) *
          ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g) := by group
      have hp_fix : ∀ n : ℕ, (p₀ ^ n)⁻¹ * b * (p₀ ^ n) = b := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, mul_inv_rev]
          calc p₀⁻¹ * (p₀ ^ n)⁻¹ * b * (p₀ ^ n * p₀) = p₀⁻¹ * ((p₀ ^ n)⁻¹ * b * p₀ ^ n) * p₀ := by group
            _ = p₀⁻¹ * b * p₀ := by rw [ih]
            _ = b := hb_p₀
      have hconj_hp : (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * b * (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1) =
          if (epsOf g).1 = 0 then b else b⁻¹ := by
        have h1 : (h ^ (epsOf g).1)⁻¹ * b * (h ^ (epsOf g).1) = if (epsOf g).1 = 0 then b else b⁻¹ := by
          rcases hfin2 (epsOf g) with hε | hε <;> rw [hε]
          · simp
          · simp [hb_h]
        calc (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * b * (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)
            = (p₀ ^ (idxOf g).1)⁻¹ * ((h ^ (epsOf g).1)⁻¹ * b * (h ^ (epsOf g).1)) * (p₀ ^ (idxOf g).1) := by group
          _ = (p₀ ^ (idxOf g).1)⁻¹ * (if (epsOf g).1 = 0 then b else b⁻¹) * (p₀ ^ (idxOf g).1) := by rw [h1]
          _ = if (epsOf g).1 = 0 then b else b⁻¹ := by
              split_ifs
              · exact hp_fix _
              · have := congrArg Inv.inv (hp_fix (idxOf g).1)
                simpa [mul_assoc] using this
      have he_fix : ∀ x : P, (x = b ∨ x = b⁻¹) →
          ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g)⁻¹ * x *
            ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g) = x := by
        rintro x (rfl | rfl)
        · rw [mul_assoc, ← hb_E _ he]; group
        · have hc : ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g) * b⁻¹ =
              b⁻¹ * ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g) :=
            (Commute.inv_right (hb_E _ he)).eq
          rw [mul_assoc, ← hc]; group
      conv_lhs => rw [hrel]
      calc ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1) * ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g))⁻¹ * b *
              ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1) * ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g))
          = ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g)⁻¹ *
              ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * b * (h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)) *
              ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g) := by group
        _ = ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g)⁻¹ *
              (if (epsOf g).1 = 0 then b else b⁻¹) *
              ((h ^ (epsOf g).1 * p₀ ^ (idxOf g).1)⁻¹ * qOut S.E g) := by rw [hconj_hp]
        _ = if (epsOf g).1 = 0 then b else b⁻¹ := by
            apply he_fix; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    rw [← conj_pow_eq, hconj1]
    split_ifs with h0
    · rfl
    · rw [inv_pow, ← zpow_natCast, ← zpow_neg, hpow_zmod4]
      simp
  have hb_add : ∀ c₁ c₂ : ZMod 4, b ^ c₁.val * b ^ c₂.val = b ^ (c₁ + c₂).val := fun c₁ c₂ => by
    rw [← pow_add]
    have hdiv := Nat.div_add_mod (c₁.val + c₂.val) 4
    have hmod : (c₁ + c₂).val = (c₁.val + c₂.val) % 4 := ZMod.val_add c₁ c₂
    rw [hmod]
    conv_lhs => rw [← hdiv, pow_add, pow_mul, pow_eq_one_of_orderOf_eq hb_ord, one_pow, one_mul]
  let f : (P ⧸ S.E) → P := fun g => b ^ (cOf g).val
  refine ⟨f, fun g => Subgroup.pow_mem _ (Subgroup.mem_zpowers b) _, ?_, ?_, ?_, ?_⟩
  · -- f 1 = 1
    obtain ⟨hε, hi⟩ := hrep_uniq 1 0 ⟨0, hm_pos⟩ (by simp)
    simp [f, cOf, hε, hi]
  · -- derivation identity
    intro g₁ g₂
    change b ^ (cOf (g₁ * g₂)).val = (qOut S.E g₂)⁻¹ * b ^ (cOf g₁).val * (qOut S.E g₂) * b ^ (cOf g₂).val
    rw [hconj_b g₂ (cOf g₁), hb_add, hcOf_mul]
  · -- mod 2 equals lam
    intro g
    refine ⟨(cOf g).val, rfl, ?_⟩
    let cast2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
    have hcast_val : ∀ x : ZMod 4, (x.val : ZMod 2) = cast2 x := fun x => by
      have : ((x.val : ℕ) : ZMod 4) = x := ZMod.natCast_zmod_val x
      conv_rhs => rw [← this, map_natCast]
    have hcast_a : cast2 a = lam r := by
      dsimp only [a]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hcast_d : cast2 d = lam t := by
      dsimp only [d]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hlam_pow : ∀ (x : P ⧸ S.E) (n : ℕ), lam (x ^ n) = (n : ZMod 2) * lam x := fun x n => by
      induction n with
      | zero =>
        have h1 : lam 1 = 0 := by have := hlam_mul 1 1; rw [mul_one] at this; exact add_left_cancel (a := lam 1) (by rw [add_zero]; exact this.symm)
        simp [h1]
      | succ n ih => rw [pow_succ, hlam_mul, ih, Nat.cast_succ]; ring
    rw [hcast_val]
    conv_rhs => rw [hrep_eq g, hlam_mul, hlam_pow, hlam_pow]
    dsimp only [cOf]
    rw [map_add, map_mul, map_natCast, hcast_a]
    rcases hfin2 (epsOf g) with hε | hε <;> rw [hε]
    · simp
    · simp [hcast_d]
  · -- f (r ^ (m / 2)) = 1
    have hm2_lt : m / 2 < m := by omega
    obtain ⟨hε, hi⟩ := hrep_uniq (r ^ (m / 2)) 0 ⟨m / 2, hm2_lt⟩ (by simp)
    have hm2_4 : ((m / 2 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff (m / 2) 4).mpr h4_dvd_m2
    change b ^ (cOf (r ^ (m / 2))).val = 1
    simp [cOf, hε, hi, hm2_4]

/-! ### Section 7.2 Main Case: `Q_{2m}` or `SD_{2m}` with `E^R = V` (Propositions 7.7 & 7.8) -/

set_option maxHeartbeats 400000 in
/-- Combined Propositions 7.7 (`corrected`) and 7.8 (`full`): Under Section 7 hypotheses,
    if `G = Q_{2m}` or `SD_{2m}` (`m = 2^j ≥ 8`) and `E^R = V`, then `P` has a noninner involution. -/
lemma MaxElemAbelian.prop_cyclic_section72 {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (U : Subgroup (P ⧸ S.E))
    (hU_S : U ≤ S.D.map (QuotientGroup.mk' S.E))
    (hU_cent : U ≤ Subgroup.center (P ⧸ S.E))
    (hU_card : Nat.card U = 2)
    (hbU : bVal (S.conjRep.restrict U) = 0)
    (hN_Y : U.comap (QuotientGroup.mk' S.E) ≤ S.Y)
    (hN_pow : ∀ a ∈ U.comap (QuotientGroup.mk' S.E), a ^ 2 ∈ S.V)
    (j k l : ℕ) (hj3 : 3 ≤ j)
    (r t : P ⧸ S.E) (hr_ord : orderOf r = 2 ^ j)
    (ht_notR : t ∉ Subgroup.zpowers r)
    (hG_cov : ∀ g : P ⧸ S.E, g ∈ Subgroup.zpowers r ∨ t⁻¹ * g ∈ Subgroup.zpowers r)
    (ht_act : t⁻¹ * r * t = r ^ k) (ht_sq : t ^ 2 = r ^ l)
    (hkl : (k = 2 ^ j - 1 ∧ l = 2 ^ j / 2) ∨ (k = 2 ^ j / 2 - 1 ∧ l = 0))
    (hER_eq_V : (S.conjRep.restrict (Subgroup.zpowers r)).fixed = S.conjRep.fixed) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := 2 ^ j
  have hm_ge8 : 8 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
  have hm2_eq : m / 2 = 2 ^ (j - 1) := by
    have : m = 2 ^ (j - 1) * 2 := by dsimp only [m]; conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    rw [this, Nat.mul_div_cancel _ (by norm_num)]
  have hm_even : 2 * (m / 2) = m := by
    rw [hm2_eq]; dsimp only [m]; conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  have h4_dvd_m : 4 ∣ m := by
    have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 (by omega); simpa [m] using this
  have h4_dvd_m2 : 4 ∣ m / 2 := by
    rw [hm2_eq]; have : 2 ^ 2 ∣ 2 ^ (j - 1) := pow_dvd_pow 2 (by omega); simpa using this
  have hk_odd : k % 2 = 1 := by rcases hkl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hk_mod4 : k % 4 = 3 := by rcases hkl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hm_dvd_k2 : m ∣ k * k - 1 := by
    have hm_pos : 1 ≤ m := by omega
    have hm2_ge4 : 4 ≤ m / 2 := by omega
    rcases hkl with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · change m ∣ (m - 1) * (m - 1) - 1
      refine ⟨m - 2, ?_⟩
      have h1 : 1 ≤ (m - 1) * (m - 1) := Nat.mul_pos (by omega) (by omega)
      zify [h1, show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
    · change m ∣ (m / 2 - 1) * (m / 2 - 1) - 1
      have hsq_eq : (m / 2 - 1) * (m / 2 - 1) - 1 = m * (2 ^ (j - 2) - 1) := by
        have h2a : m / 2 * (m / 2) = m * 2 ^ (j - 2) := by
          rw [hm2_eq]; dsimp only [m]; rw [← pow_add, ← pow_add]; congr 1; omega
        have h2b : 1 ≤ 2 ^ (j - 2) := Nat.one_le_pow _ _ (by norm_num)
        set a := m / 2 - 1
        have ha1 : m / 2 = a + 1 := by omega
        have h1 : 1 ≤ a * a := Nat.mul_pos (by omega) (by omega)
        have hLHS : a * a - 1 + m = m / 2 * (m / 2) := by
          have hm_a : m = 2 * (a + 1) := by omega
          have hsub : a * a - 1 + 1 = a * a := Nat.sub_add_cancel h1
          have hring : a * a + 2 * a + 1 = (a + 1) * (a + 1) := by ring
          rw [ha1, hm_a]; omega
        have hRHS : m * (2 ^ (j - 2) - 1) + m = m * 2 ^ (j - 2) := by
          conv_rhs => rw [show 2 ^ (j - 2) = (2 ^ (j - 2) - 1) + 1 by omega, mul_add, mul_one]
        omega
      exact ⟨2 ^ (j - 2) - 1, hsq_eq⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  obtain ⟨_, hD_ab, hb0, hY2Z, _, hz1, _, _⟩ := S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨hb2_v, hdim_ge3, _⟩ :=
    S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  -- Step 1: Z(G) = {1, r^(m/2)} = U, so Y = N and Z = V!
  have hrm : r ^ m = 1 := pow_eq_one_of_orderOf_eq hr_ord
  have hcenter_eq : ∀ z : P ⧸ S.E, z ∈ Subgroup.center (P ⧸ S.E) → z = 1 ∨ z = r ^ (m / 2) := by
    intro z hz
    rcases hG_cov z with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hza : r ^ a = z := ha
      have hfix : t⁻¹ * r ^ a * t = r ^ a := by rw [hza, mul_assoc, ← Subgroup.mem_center_iff.mp hz t]; group
      rw [← conj_zpow_eq, ht_act, ← zpow_natCast, ← zpow_mul] at hfix
      have hpow : r ^ (((k : ℤ) - 1) * a) = 1 := by
        rw [sub_mul, one_mul, zpow_sub, hfix, mul_inv_cancel]
      have hdvd := orderOf_dvd_of_zpow_eq_one' hpow
      rw [hr_ord] at hdvd
      have hk_sub : (k : ℤ) - 1 = 2 * ((k / 2 : ℕ) : ℤ) := by omega
      have hk2_odd : (k / 2) % 2 = 1 := by omega
      rw [hk_sub, mul_assoc, show (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) by omega] at hdvd
      have hdvd1 : ((m / 2 : ℕ) : ℤ) ∣ ((k / 2 : ℕ) : ℤ) * a :=
        (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
      have hcop : Nat.Coprime (m / 2) (k / 2) := by
        rw [hm2_eq]; apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have hdiv : ((m / 2 : ℕ) : ℤ) ∣ a := by
        have hnat : m / 2 ∣ (k / 2) * a.natAbs := by
          have := Int.natCast_dvd.mp hdvd1; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hnat)
      obtain ⟨s, rfl⟩ := hdiv
      have hdiv2 := Int.mul_ediv_add_emod s 2
      have hrmz : r ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact hrm
      have h2m : ((m / 2 : ℕ) : ℤ) * 2 = (m : ℤ) := by omega
      have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left; rw [← hza, ← hdiv2, h0, add_zero, ← mul_assoc, h2m, zpow_mul, hrmz, one_zpow]
      · right; rw [← hza, ← hdiv2, h1, mul_add, mul_one, zpow_add, ← mul_assoc, h2m,
          zpow_mul, hrmz, one_zpow, one_mul, zpow_natCast]
    · exfalso
      have ha' : r ^ a = t⁻¹ * z := ha
      have hz_eq : z = t * r ^ a := by rw [ha']; group
      have h1 : z⁻¹ * r * z = r := by rw [mul_assoc, Subgroup.mem_center_iff.mp hz r]; group
      have h2 : z⁻¹ * r * z = r ^ k := by
        calc z⁻¹ * r * z = r ^ (-a) * (t⁻¹ * r * t) * r ^ a := by rw [hz_eq, zpow_neg]; group
          _ = r ^ (-a) * r ^ k * r ^ a := by rw [ht_act]
          _ = r ^ k := by
              rw [← zpow_natCast, ← zpow_add, ← zpow_add]; simp only [neg_add_cancel_comm, zpow_natCast]
      rw [h1] at h2
      have hsub : r ^ (k - 1) = 1 := mul_left_cancel (a := r) (by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), mul_one]; exact h2.symm)
      have hdvd : m ∣ k - 1 := by have h0 := orderOf_dvd_of_pow_eq_one hsub; rw [hr_ord] at h0; exact h0
      have hpos : 0 < k - 1 := by rcases hkl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hle := Nat.le_of_dvd hpos hdvd
      rcases hkl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hrm2_ne1 : r ^ (m / 2) ≠ 1 := fun h1 => by
    have hdvd : m ∣ m / 2 := by have h0 := orderOf_dvd_of_pow_eq_one h1; rw [hr_ord] at h0; exact h0
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hrm2_mem_U : r ^ (m / 2) ∈ U := by
    have hU_nt : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu_ne⟩ := exists_ne (1 : U)
    have hu_eq : u.1 = r ^ (m / 2) := (hcenter_eq u.1 (hU_cent u.2)).resolve_left (fun h => hu_ne (Subtype.ext h))
    exact hu_eq ▸ u.2
  let N := U.comap (QuotientGroup.mk' S.E)
  have hY_eq_N : S.Y = N := by
    apply le_antisymm _ hN_Y
    intro y hy
    change (y : P ⧸ S.E) ∈ U
    rcases hcenter_eq (y : P ⧸ S.E) hy.2 with h1 | h2
    · rw [h1]; exact U.one_mem
    · rw [h2]; exact hrm2_mem_U
  have hZ_eq_V : S.Z = S.V := by
    apply le_antisymm _ (fun _ hv => hv.1)
    intro z hz
    obtain ⟨y, hyY, rfl⟩ := hY2Z z hz
    exact hN_pow y (show y ∈ N from hY_eq_N ▸ hyY)
  -- Step 2: Jordan block X = act r - 1 on EMod S!
  let fr : Module.End (ZMod 2) (EMod S) := S.conjRep.act r
  let X : Module.End (ZMod 2) (EMod S) := fr - 1
  have hkerX : LinearMap.ker X = S.conjRep.fixed := by
    rw [← hER_eq_V]
    ext e; constructor
    · intro he ⟨_, ⟨z, rfl⟩⟩
      have hre : S.conjRep.act r e = e := sub_eq_zero.mp he
      have hre_inv : S.conjRep.act r⁻¹ e = e := by
        have := congrArg (S.conjRep.act r⁻¹) hre
        simpa [← S.conjRep.act_mul_apply] using this.symm
      change S.conjRep.act (r ^ z) e = e
      induction z using Int.induction_on with
      | zero => simp [S.conjRep.act_one_apply]
      | succ a ih => rw [zpow_add, zpow_one, S.conjRep.act_mul_apply, ih, hre]
      | pred a ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, S.conjRep.act_mul_apply, ih, hre_inv]
    · intro he; exact sub_eq_zero.mpr (he ⟨r, Subgroup.mem_zpowers r⟩)
  have hfr_pow : ∀ a : ℕ, fr ^ a = S.conjRep.act (r ^ a) := fun a => by
    induction a with
    | zero => ext e; simp [S.conjRep.act_one_apply]
    | succ a ih =>
      ext e; rw [pow_succ', pow_succ, Module.End.mul_apply, S.conjRep.act_mul_apply, ih]
  have hX_nil : X ^ (m / 2) = 0 := by
    rw [hm2_eq, char2_pow_two_sub_id fr (j - 1), ← hm2_eq, hfr_pow]
    ext e
    change S.conjRep.act (r ^ (m / 2)) e - e = 0
    rcases hU_S hrm2_mem_U with ⟨d, hdD, hdq⟩
    rw [← hdq]; change S.conjRep.act (d : P ⧸ S.E) e - e = 0; rw [S.conjRep_act_mk]
    have h1 : d⁻¹ * (S.ofE e).1 * d = (S.ofE e).1 := by rw [mul_assoc, hdD _ (S.ofE e).2]; group
    rw [show (⟨d⁻¹ * (S.ofE e).1 * d, _⟩ : S.E) = S.ofE e from Subtype.ext h1, S.toE_ofE, sub_self]
  obtain ⟨hdims, hn_le_m2, hXn0, hker2_le, hker_top⟩ :=
    jordan_block_dims X (m / 2) (by rw [hkerX, hz1]) hX_nil
  -- Show range X = W = S.conjRep.commSub!
  have hrangeX_inv : S.conjRep.IsInv (LinearMap.range X) := by
    rintro g _ ⟨e, rfl⟩
    have hpow_fac : ∀ (a : ℕ) (x : EMod S), S.conjRep.act (r ^ a) x - x ∈ LinearMap.range X := by
      intro a x; induction a with
      | zero => simp [S.conjRep.act_one_apply]
      | succ a ih =>
        have h1 : S.conjRep.act (r ^ (a + 1)) x - x =
            X (S.conjRep.act (r ^ a) x) + (S.conjRep.act (r ^ a) x - x) := by
          rw [pow_succ, S.conjRep.act_mul_apply]
          change S.conjRep.act r (S.conjRep.act (r ^ a) x) - x =
            (S.conjRep.act r (S.conjRep.act (r ^ a) x) - S.conjRep.act (r ^ a) x) + (S.conjRep.act (r ^ a) x - x)
          abel
        rw [h1]; exact Submodule.add_mem _ ⟨_, rfl⟩ ih
    have hact_r : S.conjRep.act r (X e) ∈ LinearMap.range X := ⟨S.conjRep.act r e, by
      change S.conjRep.act r (S.conjRep.act r e) - S.conjRep.act r e =
        S.conjRep.act r (S.conjRep.act r e - e); rw [map_sub]⟩
    have hact_r_inv : S.conjRep.act r⁻¹ (X e) ∈ LinearMap.range X := ⟨S.conjRep.act r⁻¹ e, by
      change S.conjRep.act r (S.conjRep.act r⁻¹ e) - S.conjRep.act r⁻¹ e =
        S.conjRep.act r⁻¹ (S.conjRep.act r e - e)
      rw [map_sub, ← S.conjRep.act_mul_apply, ← S.conjRep.act_mul_apply, inv_mul_cancel, mul_inv_cancel]⟩
    have hact_t : S.conjRep.act t (X e) ∈ LinearMap.range X := by
      have h1 : S.conjRep.act t (X e) = S.conjRep.act (r ^ k) (S.conjRep.act t e) - S.conjRep.act t e := by
        change S.conjRep.act t (S.conjRep.act r e - e) = _
        rw [map_sub, ← S.conjRep.act_mul_apply, ← S.conjRep.act_mul_apply]
        have : r * t = t * r ^ k := by rw [← ht_act]; group
        rw [this]
      rw [h1]; exact hpow_fac k (S.conjRep.act t e)
    have hact_rp : ∀ z : ℤ, ∀ y ∈ LinearMap.range X, S.conjRep.act (r ^ z) y ∈ LinearMap.range X := by
      intro z; induction z using Int.induction_on with
      | zero => intro y hy; simpa [S.conjRep.act_one_apply] using hy
      | succ a ih =>
        rintro y hy; rw [zpow_add, zpow_one, S.conjRep.act_mul_apply]
        obtain ⟨u, hu⟩ := ih y hy
        rw [← hu]
        exact ⟨S.conjRep.act r u, by
          change S.conjRep.act r (S.conjRep.act r u) - S.conjRep.act r u =
            S.conjRep.act r (S.conjRep.act r u - u); rw [map_sub]⟩
      | pred a ih =>
        rintro y hy; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, S.conjRep.act_mul_apply]
        obtain ⟨u, hu⟩ := ih y hy
        rw [← hu]
        exact ⟨S.conjRep.act r⁻¹ u, by
          change S.conjRep.act r (S.conjRep.act r⁻¹ u) - S.conjRep.act r⁻¹ u =
            S.conjRep.act r⁻¹ (S.conjRep.act r u - u)
          rw [map_sub, ← S.conjRep.act_mul_apply, ← S.conjRep.act_mul_apply, inv_mul_cancel, mul_inv_cancel]⟩
    rcases hG_cov g with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [← hz]; exact hact_rp z (X e) ⟨e, rfl⟩
    · have hz' : r ^ z = t⁻¹ * g := hz
      have hg_eq : g = t * r ^ z := by rw [hz']; group
      rw [hg_eq, S.conjRep.act_mul_apply]
      exact hact_rp z (S.conjRep.act t (X e)) hact_t
  have hrangeX_eq_W : LinearMap.range X = S.conjRep.commSub := by
    apply le_antisymm
    · rintro _ ⟨e, rfl⟩; exact Submodule.subset_span ⟨e, r, rfl⟩
    · rw [RightRep.commSub, Submodule.span_le]
      rintro _ ⟨e, g, rfl⟩
      -- EMod S ⧸ range X has dim 1 over ZMod 2, hence cardinality 2, so G acts trivially on it!
      have hdim_quot : Module.finrank (ZMod 2) (EMod S ⧸ LinearMap.range X) = 1 := by
        have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range X)
        have h2 := hdims 1 (by omega); rw [pow_one] at h2; omega
      have : Finite (EMod S ⧸ LinearMap.range X) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
      have hcard_quot : Nat.card (EMod S ⧸ LinearMap.range X) = 2 := by
        have : Fintype (EMod S ⧸ LinearMap.range X) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim_quot]; norm_num
      have hq_triv : ∀ q : EMod S ⧸ LinearMap.range X,
          (S.conjRep.quot (LinearMap.range X) hrangeX_inv).act g q = q := by
        intro q
        by_cases hq0 : q = 0
        · rw [hq0, map_zero]
        · have hne0 : (S.conjRep.quot (LinearMap.range X) hrangeX_inv).act g q ≠ 0 := fun h0 =>
            hq0 (((S.conjRep.quot (LinearMap.range X) hrangeX_inv).act_bijective g).1 (by rw [h0, map_zero]))
          by_contra hne
          have h3 : 3 ≤ Nat.card (EMod S ⧸ LinearMap.range X) := by
            let f : Fin 3 → (EMod S ⧸ LinearMap.range X) := fun i => match i with
              | ⟨0, _⟩ => 0 | ⟨1, _⟩ => q | ⟨2, _⟩ => (S.conjRep.quot (LinearMap.range X) hrangeX_inv).act g q
            have hinj : Function.Injective f := by
              intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
              · exact absurd hij.symm hq0
              · exact absurd hij.symm hne0
              · exact absurd hij hq0
              · exact absurd hij.symm hne
              · exact absurd hij hne0
              · exact absurd hij hne
            have : Fintype (EMod S ⧸ LinearMap.range X) := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj
          omega
      have h1 := hq_triv (Submodule.Quotient.mk e)
      exact (Submodule.Quotient.eq (LinearMap.range X)).mp h1
  -- Step 3: Lift r, t to p₀, h ∈ P, set b = p₀^(m/2), prove b^2 = v, b^p₀ = b, b^h = b⁻¹!
  obtain ⟨p₀, hp₀_mk⟩ := QuotientGroup.mk_surjective r
  obtain ⟨h, hh_mk⟩ := QuotientGroup.mk_surjective t
  let b : P := p₀ ^ (m / 2)
  have hb_mk : (b : P ⧸ S.E) = r ^ (m / 2) := by rw [QuotientGroup.mk_pow, hp₀_mk]
  have hbN : b ∈ N := by change (b : P ⧸ S.E) ∈ U; rw [hb_mk]; exact hrm2_mem_U
  have hb_notE : b ∉ S.E := fun hE => hrm2_ne1 (by rw [← hb_mk]; exact (QuotientGroup.eq_one_iff b).mpr hE)
  have hb2 : b ^ 2 = v.1 := hb2_v b hbN hb_notE
  have hb4 : b ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hb2, S.hexp v.1 v.2.2]
  have hb_ord : orderOf b = 4 := by
    have hdvd : orderOf b ∣ 4 := orderOf_dvd_of_pow_eq_one hb4
    have h1 : orderOf b ≠ 1 := fun h1 => hb_notE (orderOf_eq_one_iff.mp h1 ▸ S.E.one_mem)
    have h2 : orderOf b ≠ 2 := fun h2 => hv_ne (hb2 ▸ pow_eq_one_of_orderOf_eq h2)
    obtain ⟨c, hc⟩ := hdvd
    have hc_pos : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    have hc_le : c ≤ 4 := by
      have hpos := orderOf_pos b
      have : 1 * c ≤ orderOf b * c := Nat.mul_le_mul_right c hpos
      omega
    interval_cases c <;> omega
  have hb_E : ∀ e ∈ S.E, e * b = b * e := fun e he => (hN_Y hbN).1 e he
  have hb_p₀ : p₀⁻¹ * b * p₀ = b := by
    dsimp only [b]
    have hc : p₀ ^ (m / 2) * p₀ = p₀ * p₀ ^ (m / 2) := ((Commute.refl p₀).pow_left _).eq
    calc p₀⁻¹ * p₀ ^ (m / 2) * p₀ = p₀⁻¹ * (p₀ ^ (m / 2) * p₀) := by rw [mul_assoc]
      _ = p₀⁻¹ * (p₀ * p₀ ^ (m / 2)) := by rw [hc]
      _ = p₀ ^ (m / 2) := by group
  have hP_cov_right : ∀ g : P, ∃ (a : ℤ) (e : S.E), g = p₀ ^ a * e.1 ∨ g = p₀ ^ a * e.1 * h := fun g => by
    have hG_cov_right : ∀ q : P ⧸ S.E, q ∈ Subgroup.zpowers r ∨ q * t⁻¹ ∈ Subgroup.zpowers r := fun q => by
      rcases hG_cov q with h1 | h2
      · exact Or.inl h1
      · right
        have hq : q = t * (t⁻¹ * q) := by group
        have htr : t⁻¹ * q ∈ Subgroup.zpowers r := h2
        rcases htr with ⟨z, hz⟩
        have hz' : r ^ z = t⁻¹ * q := hz
        have hconj_t : t * r ^ z * t⁻¹ ∈ Subgroup.zpowers r := by
          have ht2_inv : t * r * t⁻¹ = r ^ k := by
            have h1 : t⁻¹ * r * t = r ^ k := ht_act
            have h2 : t * (t⁻¹ * r * t) * t⁻¹ = r := by group
            have h3 : (t ^ 2)⁻¹ * r * t ^ 2 = r := by
              rw [ht_sq]; have := ((Commute.refl r).pow_left l).eq
              calc (r ^ l)⁻¹ * r * r ^ l = (r ^ l)⁻¹ * (r ^ l * r) := by rw [mul_assoc, ← this]
                _ = r := by group
            calc t * r * t⁻¹ = t ^ 2 * (t⁻¹ * r * t) * (t ^ 2)⁻¹ := by rw [sq]; group
              _ = t ^ 2 * r ^ k * (t ^ 2)⁻¹ := by rw [h1]
              _ = (t ^ 2 * r * (t ^ 2)⁻¹) ^ k := by
                  have := conj_pow_eq (t ^ 2)⁻¹ r k; simpa using this.symm
              _ = r ^ k := by
                  have h4 : t ^ 2 * r * (t ^ 2)⁻¹ = r := by
                    calc t ^ 2 * r * (t ^ 2)⁻¹ = t ^ 2 * ((t ^ 2)⁻¹ * r * t ^ 2) * (t ^ 2)⁻¹ := by rw [h3]
                      _ = r := by group
                  rw [h4]
          have hcz := conj_zpow_eq t⁻¹ r z; simp only [inv_inv] at hcz
          rw [← hcz, ht2_inv, ← zpow_natCast, ← zpow_mul]
          exact ⟨(k : ℤ) * z, rfl⟩
        have : q * t⁻¹ = t * r ^ z * t⁻¹ := by rw [hz']; group
        rw [this]; exact hconj_t
    rcases hG_cov_right (g : P ⧸ S.E) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hq : ((p₀ ^ a : P) : P ⧸ S.E) = (g : P ⧸ S.E) := by rw [QuotientGroup.mk_zpow, hp₀_mk]; exact ha
      exact ⟨a, ⟨(p₀ ^ a)⁻¹ * g, QuotientGroup.eq.mp hq⟩, Or.inl (by group)⟩
    · have hq : ((p₀ ^ a : P) : P ⧸ S.E) = ((g * h⁻¹ : P) : P ⧸ S.E) := by
        rw [QuotientGroup.mk_zpow, hp₀_mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hh_mk]; exact ha
      exact ⟨a, ⟨(p₀ ^ a)⁻¹ * (g * h⁻¹), QuotientGroup.eq.mp hq⟩, Or.inr (by group)⟩
  have hb_conj_cases : ∀ g : P, g⁻¹ * b * g = b ∨ g⁻¹ * b * g = h⁻¹ * b * h := fun g => by
    have hpe_fix : ∀ (a : ℤ) (e : S.E), (p₀ ^ a * e.1)⁻¹ * b * (p₀ ^ a * e.1) = b := fun a e => by
      have hp_fix : (p₀ ^ a)⁻¹ * b * p₀ ^ a = b := by
        induction a using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one]
          calc (p₀ ^ (n : ℤ) * p₀)⁻¹ * b * (p₀ ^ (n : ℤ) * p₀)
              = p₀⁻¹ * ((p₀ ^ (n : ℤ))⁻¹ * b * p₀ ^ (n : ℤ)) * p₀ := by group
            _ = p₀⁻¹ * b * p₀ := by rw [ih]
            _ = b := hb_p₀
        | pred n ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
          have hp_inv : p₀ * b * p₀⁻¹ = b := by
            calc p₀ * b * p₀⁻¹ = p₀ * (p₀⁻¹ * b * p₀) * p₀⁻¹ := by rw [hb_p₀]
              _ = b := by group
          calc (p₀ ^ (-(n : ℤ)) * p₀⁻¹)⁻¹ * b * (p₀ ^ (-(n : ℤ)) * p₀⁻¹)
              = p₀ * ((p₀ ^ (-(n : ℤ)))⁻¹ * b * p₀ ^ (-(n : ℤ))) * p₀⁻¹ := by group
            _ = p₀ * b * p₀⁻¹ := by rw [ih]
            _ = b := hp_inv
      calc (p₀ ^ a * e.1)⁻¹ * b * (p₀ ^ a * e.1) = e.1⁻¹ * ((p₀ ^ a)⁻¹ * b * p₀ ^ a) * e.1 := by group
        _ = e.1⁻¹ * b * e.1 := by rw [hp_fix]
        _ = e.1⁻¹ * (e.1 * b) := by rw [mul_assoc, hb_E e.1 e.2]
        _ = b := by group
    obtain ⟨a, e, h1 | h2⟩ := hP_cov_right g
    · left; rw [h1, hpe_fix]
    · right
      calc g⁻¹ * b * g = h⁻¹ * ((p₀ ^ a * e.1)⁻¹ * b * (p₀ ^ a * e.1)) * h := by rw [h2]; group
        _ = h⁻¹ * b * h := by rw [hpe_fix]
  have hb_h : h⁻¹ * b * h = b⁻¹ := by
    have hbh_ne_b : h⁻¹ * b * h ≠ b := fun heq => by
      have hbZ : b ∈ S.Z := by
        change b ∈ Subgroup.center P; rw [Subgroup.mem_center_iff]; intro g
        have h1 : g⁻¹ * b * g = b := by
          rcases hb_conj_cases g with h1 | h2
          · exact h1
          · rw [h2, heq]
        calc g * b = g * (g⁻¹ * b * g) := by rw [h1]
          _ = b * g := by group
      exact hb_notE ((hZ_eq_V ▸ hbZ).2)
    let e : P := b⁻¹ * (h⁻¹ * b * h)
    have he_ne1 : e ≠ 1 := fun h1 => hbh_ne_b (by
      calc h⁻¹ * b * h = b * (b⁻¹ * (h⁻¹ * b * h)) := by group
        _ = b := by rw [show b⁻¹ * (h⁻¹ * b * h) = 1 from h1, mul_one])
    have heE : e ∈ S.E := by
      apply (QuotientGroup.eq_one_iff e).mp
      dsimp only [e]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hh_mk, hb_mk]
      have htr : t⁻¹ * r ^ (m / 2) * t = r ^ (m / 2) := by
        rw [mul_assoc, ← Subgroup.mem_center_iff.mp (hU_cent hrm2_mem_U) t]; group
      rw [htr, inv_mul_cancel]
    have hbh_N : h⁻¹ * b * h ∈ N := by
      change ((h⁻¹ * b * h : P) : P ⧸ S.E) ∈ U
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hh_mk, hb_mk]
      have htr : t⁻¹ * r ^ (m / 2) * t = r ^ (m / 2) := by
        rw [mul_assoc, ← Subgroup.mem_center_iff.mp (hU_cent hrm2_mem_U) t]; group
      rw [htr]; exact hrm2_mem_U
    have he_inv : e⁻¹ = e := mul_left_cancel (a := e) (by rw [mul_inv_cancel, ← sq, S.hexp e heE])
    have he_cent : e ∈ S.Z := by
      change e ∈ Subgroup.center P; rw [Subgroup.mem_center_iff]; intro g
      -- Conjugation by g permutes {b, h⁻¹ * b * h}!
      have hconj_b := hb_conj_cases g
      have hconj_bh : g⁻¹ * (h⁻¹ * b * h) * g = b ∨ g⁻¹ * (h⁻¹ * b * h) * g = h⁻¹ * b * h := by
        have := hb_conj_cases (h * g)
        simpa [mul_assoc] using this
      have hne_conj : g⁻¹ * b * g ≠ g⁻¹ * (h⁻¹ * b * h) * g := fun h1 => hbh_ne_b (by
        calc h⁻¹ * b * h = g * (g⁻¹ * (h⁻¹ * b * h) * g) * g⁻¹ := by group
          _ = g * (g⁻¹ * b * g) * g⁻¹ := by rw [← h1]
          _ = b := by group)
      have hge : g⁻¹ * e * g = e := by
        dsimp only [e]
        have hmul : g⁻¹ * (b⁻¹ * (h⁻¹ * b * h)) * g = (g⁻¹ * b * g)⁻¹ * (g⁻¹ * (h⁻¹ * b * h) * g) := by group
        rw [hmul]
        rcases hconj_b with hb1 | hb2 <;> rcases hconj_bh with hbh1 | hbh2
        · exfalso; exact hne_conj (hb1.trans hbh1.symm)
        · rw [hb1, hbh2]
        · rw [hb2, hbh1]
          have hinv_e : (h⁻¹ * b * h)⁻¹ * b = e⁻¹ := by dsimp only [e]; group
          rw [hinv_e, he_inv]
        · exfalso; exact hne_conj (hb2.trans hbh2.symm)
      calc g * e = g * (g⁻¹ * e * g) := by rw [hge]
        _ = e * g := by group
    have heV : e ∈ S.V := ⟨he_cent, heE⟩
    have he_eq_v : e = v.1 := (hv_uniq e heV).resolve_left he_ne1
    have hb3 : b ^ 3 = b⁻¹ := mul_left_cancel (a := b) (by
      rw [← pow_succ', hb4, mul_inv_cancel])
    calc h⁻¹ * b * h = b * e := by dsimp only [e]; group
      _ = b * b ^ 2 := by rw [he_eq_v, hb2]
      _ = b ^ 3 := by rw [← pow_succ']
      _ = b⁻¹ := hb3
  -- Step 4: Split n < m / 2 (Proposition 7.7) vs n = m / 2 (Proposition 7.8)!
  set n := Module.finrank (ZMod 2) (EMod S)
  by_cases hn_lt : n < m / 2
  · -- Proposition 7.7 (`corrected`): construct β(g) = g * δ(g) * f(gE)!
    set v0 := S.toE ⟨v.1, v.2.2⟩
    have hv0_ne : v0 ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h0))
    have hv0_fix : v0 ∈ S.conjRep.fixed := (S.mem_fixed_conjRep_iff _).mpr v.2.1
    have hV_span : S.conjRep.fixed = Submodule.span (ZMod 2) {v0} :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv0_fix)
        (by rw [hz1, finrank_span_singleton hv0_ne])).symm
    have : Nontrivial (EMod S) := ⟨v0, 0, hv0_ne⟩
    obtain ⟨φ, hφ_ne, hφ_inv⟩ := RightRep.exists_ne_zero_inv_dual hG_p S.conjRep
    let s : EMod S →ₗ[ZMod 2] EMod S :=
      { toFun := fun x => φ x • v0
        map_add' := fun a b => by rw [map_add, add_smul]
        map_smul' := fun c a => by simp [smul_smul] }
    have hsV : ∀ x, s x ∈ S.conjRep.fixed := fun x => S.conjRep.fixed.smul_mem _ hv0_fix
    have hsequiv : ∀ g : P ⧸ S.E, ∀ x : EMod S, s (S.conjRep.act g x) = s x := fun g x => by
      change φ (S.conjRep.act g x) • v0 = φ x • v0; rw [hφ_inv]
    have hs_W : ∀ x ∈ S.conjRep.commSub, s x = 0 := fun x hx => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, g, rfl⟩; rw [map_sub, hsequiv, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    obtain ⟨hVW, _, _, _, _⟩ := S.transfer_lemmas hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU
    have hs_kerV : ∀ x ∈ S.conjRep.fixed, s x = 0 := fun x hx => hs_W x (hVW hx)
    have hs_ne : s ≠ 0 := fun h0 => by
      apply hφ_ne; ext x
      have h1 := congrArg (fun f : EMod S →ₗ[ZMod 2] EMod S => f x) h0
      change φ x • v0 = 0 at h1
      rcases smul_eq_zero.mp h1 with h | hv
      · exact h
      · exact absurd hv hv0_ne
    obtain ⟨δ, hδ_der, hδE, _, _⟩ := S.lift_transvection hP hsat hb_le s hsV hsequiv hs_kerV
    -- Compute δ(b) = δ(p₀^(m/2)) = (∑_{i < m/2} fr^i)(δ p₀) = X^(m/2 - 1)(δ p₀) = 0!
    have hδ_pow : ∀ a : ℕ, δ (p₀ ^ a) = (∑ i ∈ Finset.range a, fr ^ i) (δ p₀) := fun a => by
      induction a with
      | zero => simp [der_one _ hδ_der]
      | succ a ih =>
        rw [pow_succ, hδ_der (p₀ ^ a) p₀, ih]
        change S.conjRep.act (p₀ : P ⧸ S.E) ((∑ i ∈ Finset.range a, fr ^ i) (δ p₀)) + δ p₀ =
          (∑ i ∈ Finset.range (a + 1), fr ^ i) (δ p₀)
        rw [hp₀_mk]
        change fr ((∑ i ∈ Finset.range a, fr ^ i) (δ p₀)) + δ p₀ =
          (∑ i ∈ Finset.range (a + 1), fr ^ i) (δ p₀)
        rw [Finset.sum_range_succ']
        simp only [pow_zero, LinearMap.add_apply, Module.End.one_apply, LinearMap.sum_apply, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', Module.End.mul_apply]
    have hδb0 : δ b = 0 := by
      dsimp only [b]
      rw [hδ_pow (m / 2), hm2_eq, char2_geom_sum_eq_pow_sub_id fr (j - 1)]
      have hge : n ≤ 2 ^ (j - 1) - 1 := by omega
      have hzero : X ^ (2 ^ (j - 1) - 1) = 0 := by
        rw [show 2 ^ (j - 1) - 1 = n + (2 ^ (j - 1) - 1 - n) by omega, pow_add, hXn0, zero_mul]
      change (X ^ (2 ^ (j - 1) - 1)) (δ p₀) = 0
      rw [hzero]; rfl
    -- Character θ : G → ZMod 2 with s(δ g) = θ(gE) • v0!
    have hφδ_mul : ∀ g₁ g₂ : P, φ (δ (g₁ * g₂)) = φ (δ g₁) + φ (δ g₂) := fun g₁ g₂ => by
      rw [hδ_der g₁ g₂, map_add]
      change φ (S.conjRep.act (g₂ : P ⧸ S.E) (δ g₁)) + φ (δ g₂) = _
      rw [hφ_inv]
    have hφδ_E : ∀ e : S.E, φ (δ e.1) = 0 := fun e => by
      rw [hδE e]
      have h0 : s (s (S.toE e)) = 0 := hs_kerV _ (hsV _)
      change φ (φ (S.toE e) • v0) = 0
      have h1 : φ (s (S.toE e)) • v0 = 0 := h0
      rcases smul_eq_zero.mp h1 with h | hv
      · exact h
      · exact absurd hv hv0_ne
    have hφδ_const : ∀ g₁ g₂ : P, (g₁ : P ⧸ S.E) = (g₂ : P ⧸ S.E) → φ (δ g₁) = φ (δ g₂) := fun g₁ g₂ hq => by
      have he : g₁⁻¹ * g₂ ∈ S.E := QuotientGroup.eq.mp hq
      have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hg₂, hφδ_mul, hφδ_E ⟨g₁⁻¹ * g₂, he⟩, add_zero]
    let θ : (P ⧸ S.E) → ZMod 2 := fun q => φ (δ (qOut S.E q))
    have hθ_mk : ∀ g : P, θ (g : P ⧸ S.E) = φ (δ g) := fun g => hφδ_const _ _ (qOut_mk S.E _)
    have hθ_mul : ∀ q₁ q₂ : P ⧸ S.E, θ (q₁ * q₂) = θ q₁ + θ q₂ := fun q₁ q₂ => by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [← QuotientGroup.mk_mul, hθ_mk, hθ_mk, hθ_mk, hφδ_mul]
    obtain ⟨f, hf_b, hf1, hf_der, hf_mod, hfu⟩ :=
      lemma_correction S j k l hj3 r t hr_ord ht_notR hG_cov ht_act ht_sq hkl p₀ h b hp₀_mk hh_mk
        hb_ord hb_E hb_p₀ hb_h θ hθ_mul
    -- Define β(g) = g * ofE(δ g) * f(gE), verify β is a hom, β^2 = 1, and apply lemma_outer!
    have hfN : ∀ q : P ⧸ S.E, f q ∈ N := fun q => Subgroup.zpowers_le.mpr hbN (hf_b q)
    have hf_conj : ∀ (g : P) (q : P ⧸ S.E), (qOut S.E (g : P ⧸ S.E))⁻¹ * f q * (qOut S.E (g : P ⧸ S.E)) =
        g⁻¹ * f q * g := fun g q => by
      have he : g⁻¹ * qOut S.E (g : P ⧸ S.E) ∈ S.E := QuotientGroup.eq.mp (qOut_mk S.E (g : P ⧸ S.E)).symm
      have hrel : qOut S.E (g : P ⧸ S.E) = g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)) := by group
      have hfq_E : (g⁻¹ * qOut S.E (g : P ⧸ S.E)) * (g⁻¹ * f q * g) = (g⁻¹ * f q * g) * (g⁻¹ * qOut S.E (g : P ⧸ S.E)) := by
        have hN_conj : g⁻¹ * f q * g ∈ N := by
          change ((g⁻¹ * f q * g : P) : P ⧸ S.E) ∈ U
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          have hfZ : (f q : P ⧸ S.E) ∈ Subgroup.center (P ⧸ S.E) := hU_cent (hfN q)
          have hgf : (g : P ⧸ S.E)⁻¹ * (f q : P ⧸ S.E) * (g : P ⧸ S.E) = (f q : P ⧸ S.E) := by
            rw [mul_assoc, ← Subgroup.mem_center_iff.mp hfZ (g : P ⧸ S.E)]; group
          rw [hgf]; exact hfN q
        exact (hN_Y hN_conj).1 _ he
      conv_lhs => rw [hrel]
      calc (g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)))⁻¹ * f q * (g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)))
          = (g⁻¹ * qOut S.E (g : P ⧸ S.E))⁻¹ * (g⁻¹ * f q * g) * (g⁻¹ * qOut S.E (g : P ⧸ S.E)) := by group
        _ = (g⁻¹ * qOut S.E (g : P ⧸ S.E))⁻¹ * ((g⁻¹ * qOut S.E (g : P ⧸ S.E)) * (g⁻¹ * f q * g)) := by
              rw [mul_assoc, ← hfq_E]
        _ = g⁻¹ * f q * g := by group
    let βFun : P → P := fun g => g * (S.ofE (δ g)).1 * f (g : P ⧸ S.E)
    have hβ_mul : ∀ g₁ g₂ : P, βFun (g₁ * g₂) = βFun g₁ * βFun g₂ := fun g₁ g₂ => by
      dsimp only [βFun]
      rw [hδ_der g₁ g₂, S.ofE_add, Subgroup.coe_mul, QuotientGroup.mk_mul, hf_der, hf_conj]
      have hact_δ : (S.ofE ((S.conjRep.inflate (QuotientGroup.mk' S.E)).act g₂ (δ g₁))).1 = g₂⁻¹ * (S.ofE (δ g₁)).1 * g₂ := by
        change (S.ofE (S.conjRep.act (g₂ : P ⧸ S.E) (δ g₁))).1 = _
        rw [S.conjRep_act_mk, S.ofE_toE]
      rw [hact_δ]
      have hcomm_N : (S.ofE (δ g₂)).1 * (g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂) =
          (g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂) * (S.ofE (δ g₂)).1 := by
        have hN_conj : g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂ ∈ N := by
          change ((g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂ : P) : P ⧸ S.E) ∈ U
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          have hfZ : (f (g₁ : P ⧸ S.E) : P ⧸ S.E) ∈ Subgroup.center (P ⧸ S.E) := hU_cent (hfN _)
          have hgf : (g₂ : P ⧸ S.E)⁻¹ * (f (g₁ : P ⧸ S.E) : P ⧸ S.E) * (g₂ : P ⧸ S.E) = (f (g₁ : P ⧸ S.E) : P ⧸ S.E) := by
            rw [mul_assoc, ← Subgroup.mem_center_iff.mp hfZ (g₂ : P ⧸ S.E)]; group
          rw [hgf]; exact hfN _
        exact (hN_Y hN_conj).1 _ (S.ofE _).2
      calc g₁ * g₂ * (g₂⁻¹ * (S.ofE (δ g₁)).1 * g₂ * (S.ofE (δ g₂)).1) *
              (g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂ * f (g₂ : P ⧸ S.E))
          = g₁ * (S.ofE (δ g₁)).1 * g₂ * ((S.ofE (δ g₂)).1 * (g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂)) *
              f (g₂ : P ⧸ S.E) := by group
        _ = g₁ * (S.ofE (δ g₁)).1 * g₂ * ((g₂⁻¹ * f (g₁ : P ⧸ S.E) * g₂) * (S.ofE (δ g₂)).1) *
              f (g₂ : P ⧸ S.E) := by rw [hcomm_N]
        _ = g₁ * (S.ofE (δ g₁)).1 * f (g₁ : P ⧸ S.E) * (g₂ * (S.ofE (δ g₂)).1 * f (g₂ : P ⧸ S.E)) := by group
    let βHom : P →* P :=
      { toFun := βFun
        map_one' := by simp [βFun, der_one _ hδ_der, hf1]
        map_mul' := hβ_mul }
    have hβ_b : βHom b = b := by
      change b * (S.ofE (δ b)).1 * f (b : P ⧸ S.E) = b
      rw [hδb0, S.ofE_zero, Subgroup.coe_one, mul_one, hb_mk, hfu, mul_one]
    have hβ_E : ∀ e : S.E, βHom e.1 = e.1 * (S.ofE (s (S.toE e))).1 := fun e => by
      change e.1 * (S.ofE (δ e.1)).1 * f (e.1 : P ⧸ S.E) = _
      rw [hδE e, (QuotientGroup.eq_one_iff e.1).mpr e.2, hf1, mul_one]
    have hβ_inv : Function.LeftInverse βHom βHom := fun g => by
      obtain ⟨c, hfc, hc_mod⟩ := hf_mod (g : P ⧸ S.E)
      have hβ_f : βHom (f (g : P ⧸ S.E)) = f (g : P ⧸ S.E) := by rw [hfc, map_pow, hβ_b]
      have hbc2 : b ^ c * b ^ c = v.1 ^ c := by rw [← pow_add, ← two_mul, pow_mul, hb2]
      have hv_pow : v.1 ^ c = (S.ofE (θ (g : P ⧸ S.E) • v0)).1 := by
        have h1 : c % 2 = 0 ∨ c % 2 = 1 := by omega
        have hdiv := Nat.div_add_mod c 2
        have hcast : (c : ZMod 2) = ((c % 2 : ℕ) : ZMod 2) := by
          have := congrArg (Nat.cast (R := ZMod 2)) hdiv
          push_cast at this; simpa using this.symm
        rcases h1 with h0 | h1'
        · have hθ0 : θ (g : P ⧸ S.E) = 0 := by rw [← hc_mod, hcast, h0]; simp
          rw [hθ0, zero_smul, S.ofE_zero, Subgroup.coe_one, ← hdiv, h0, add_zero, pow_mul,
            S.hexp v.1 v.2.2, one_pow]
        · have hθ1 : θ (g : P ⧸ S.E) = 1 := by rw [← hc_mod, hcast, h1']; simp
          rw [hθ1, one_smul, S.ofE_toE, ← hdiv, h1', pow_add, pow_mul, S.hexp v.1 v.2.2, one_pow,
            one_mul, pow_one]
      have hsδ : (S.ofE (s (δ g))).1 = (S.ofE (θ (g : P ⧸ S.E) • v0)).1 := by
        rw [hθ_mk g]; rfl
      have hcomm_v : f (g : P ⧸ S.E) * ((S.ofE (δ g)).1 * (S.ofE (s (δ g))).1) =
          ((S.ofE (δ g)).1 * (S.ofE (s (δ g))).1) * f (g : P ⧸ S.E) := by
        exact ((hN_Y (hfN _)).1 _ (S.E.mul_mem (S.ofE _).2 (S.ofE _).2)).symm
      change βHom (g * (S.ofE (δ g)).1 * f (g : P ⧸ S.E)) = g
      rw [map_mul, map_mul, hβ_E (S.ofE (δ g)), S.toE_ofE, hβ_f]
      change (g * (S.ofE (δ g)).1 * f (g : P ⧸ S.E)) * ((S.ofE (δ g)).1 * (S.ofE (s (δ g))).1) *
          f (g : P ⧸ S.E) = g
      calc g * (S.ofE (δ g)).1 * f (g : P ⧸ S.E) * ((S.ofE (δ g)).1 * (S.ofE (s (δ g))).1) * f (g : P ⧸ S.E)
          = g * (S.ofE (δ g)).1 * (f (g : P ⧸ S.E) * ((S.ofE (δ g)).1 * (S.ofE (s (δ g))).1)) * f (g : P ⧸ S.E) := by group
        _ = g * (S.ofE (δ g)).1 * (((S.ofE (δ g)).1 * (S.ofE (s (δ g))).1) * f (g : P ⧸ S.E)) * f (g : P ⧸ S.E) := by
              rw [hcomm_v]
        _ = g * ((S.ofE (δ g)).1 ^ 2) * (S.ofE (s (δ g))).1 * (f (g : P ⧸ S.E) * f (g : P ⧸ S.E)) := by
              rw [sq]; group
        _ = g * 1 * (S.ofE (θ (g : P ⧸ S.E) • v0)).1 * (S.ofE (θ (g : P ⧸ S.E) • v0)).1 := by
              rw [S.hexp _ (S.ofE _).2, hsδ, hfc, hbc2, hv_pow]
        _ = g * ((S.ofE (θ (g : P ⧸ S.E) • v0)).1 ^ 2) := by rw [mul_one, mul_assoc, sq]
        _ = g := by rw [S.hexp _ (S.ofE _).2, mul_one]
    let β : MulAut P := MulEquiv.ofBijective βHom ⟨hβ_inv.injective, hβ_inv.surjective⟩
    have hβ_sq : β ^ 2 = 1 := by rw [sq]; ext g; exact hβ_inv g
    exact ⟨β, S.lemma_outer hP hsat hD_gt hb_le β hβ_sq s hs_ne hsV hβ_E⟩
  · -- Proposition 7.8 (`full`, n = m / 2): adjust h by e ∈ E so p₀^h = p₀^k, h^2 ≡ p₀^l mod W, then supplement!
    have hn_eq : n = m / 2 := by omega
    have hm2_pos : 1 ≤ m / 2 := by omega
    set σ : Module.End (ZMod 2) (EMod S) := ∑ i ∈ Finset.range (m / 2), fr ^ i
    have hσ_eq : σ = X ^ (m / 2 - 1) := by
      dsimp only [σ]; rw [hm2_eq, char2_geom_sum_eq_pow_sub_id fr (j - 1)]
    have hkerσ : LinearMap.ker σ = LinearMap.range X := by
      rw [hσ_eq]; exact hker_top hn_eq hm2_pos
    -- Write h⁻¹ * p₀ * h = p₀^k * e₁ with e₁ ∈ E!
    have he1_mem : (p₀ ^ k)⁻¹ * (h⁻¹ * p₀ * h) ∈ S.E := by
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, hh_mk, hp₀_mk, ht_act, inv_mul_cancel]
    let e₁ : S.E := ⟨(p₀ ^ k)⁻¹ * (h⁻¹ * p₀ * h), he1_mem⟩
    have hhp₀ : h⁻¹ * p₀ * h = p₀ ^ k * e₁.1 := by dsimp only [e₁]; group
    -- Power formula: (p₀^k * e₁)^a = p₀^(k*a) * ofE((∑_{i < a} fr^(k*i)) (toE e₁))!
    have hpow_pe : ∀ a : ℕ, (p₀ ^ k * e₁.1) ^ a =
        p₀ ^ (k * a) * (S.ofE ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁))).1 := fun a => by
      induction a with
      | zero => simp [S.ofE_zero]
      | succ a ih =>
        rw [pow_succ, ih]
        have hconj : (p₀ ^ k)⁻¹ * (S.ofE ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁))).1 * p₀ ^ k =
            (S.ofE ((fr ^ k) ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁)))).1 := by
          rw [hfr_pow k, ← hp₀_mk, ← QuotientGroup.mk_pow, S.conjRep_act_mk, S.ofE_toE]
        have hsum_step : (fr ^ k) ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁)) + S.toE e₁ =
            (∑ i ∈ Finset.range (a + 1), fr ^ (k * i)) (S.toE e₁) := by
          rw [Finset.sum_range_succ']
          simp only [mul_zero, pow_zero, LinearMap.add_apply, Module.End.one_apply, LinearMap.sum_apply, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Module.End.mul_apply, ← pow_add, show k + k * i = k * (i + 1) by ring]
        calc p₀ ^ (k * a) * (S.ofE ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁))).1 * (p₀ ^ k * e₁.1)
            = (p₀ ^ (k * a) * p₀ ^ k) *
                ((p₀ ^ k)⁻¹ * (S.ofE ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁))).1 * p₀ ^ k) * e₁.1 := by group
          _ = p₀ ^ (k * (a + 1)) * ((S.ofE ((fr ^ k) ((∑ i ∈ Finset.range a, fr ^ (k * i)) (S.toE e₁)))).1 *
                (S.ofE (S.toE e₁)).1) := by rw [← pow_add, show k * a + k = k * (a + 1) by ring, hconj, S.ofE_toE]; group
          _ = p₀ ^ (k * (a + 1)) * (S.ofE ((∑ i ∈ Finset.range (a + 1), fr ^ (k * i)) (S.toE e₁))).1 := by
              rw [← Subgroup.coe_mul, ← S.ofE_add, hsum_step]
    -- Since k is odd and fr^(m/2) = 1, ∑_{i < m/2} fr^(k*i) = σ!
    have hfr_m2 : fr ^ (m / 2) = 1 := by
      have h1 : X ^ (m / 2) = fr ^ (m / 2) - 1 := by
        rw [hm2_eq, char2_pow_two_sub_id fr (j - 1), ← hm2_eq]
      rw [hX_nil] at h1; exact (sub_eq_zero.mp h1.symm)
    have hsum_k : (∑ i ∈ Finset.range (m / 2), fr ^ (k * i)) = σ := by
      have hfr_mod : ∀ a : ℕ, fr ^ a = fr ^ (a % (m / 2)) := fun a => by
        conv_lhs => rw [← Nat.div_add_mod a (m / 2), pow_add, pow_mul, hfr_m2, one_pow, one_mul]
      dsimp only [σ]
      have hcop : Nat.Coprime k (m / 2) := by
        rw [hm2_eq]; apply Nat.Coprime.pow_right
        apply Nat.Coprime.symm; rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      let perm : Fin (m / 2) → Fin (m / 2) := fun i => ⟨(k * i.1) % (m / 2), Nat.mod_lt _ (by omega)⟩
      have hperm_inj : Function.Injective perm := fun i₁ i₂ heq => by
        have hmod : k * i₁.1 ≡ k * i₂.1 [MOD m / 2] := congrArg Fin.val heq
        wlog hle : i₁.1 ≤ i₂.1 generalizing i₁ i₂
        · exact (this i₂ i₁ heq.symm hmod.symm (by omega)).symm
        have hdvd : m / 2 ∣ k * (i₂.1 - i₁.1) := by
          have : k * i₂.1 - k * i₁.1 = k * (i₂.1 - i₁.1) := by rw [Nat.mul_sub]
          rw [← this]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left k hle)).mp hmod
        have hdvd2 : m / 2 ∣ i₂.1 - i₁.1 := hcop.symm.dvd_of_dvd_mul_left hdvd
        have h0 : i₂.1 - i₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
        exact Fin.ext (by omega)
      have hperm_bij : Function.Bijective perm := ⟨hperm_inj, Finite.injective_iff_surjective.mp hperm_inj⟩
      rw [← Fin.sum_univ_eq_sum_range (fun i => fr ^ (k * i)), ← Fin.sum_univ_eq_sum_range (fun i => fr ^ i)]
      calc ∑ i : Fin (m / 2), fr ^ (k * i.1) = ∑ i : Fin (m / 2), fr ^ (perm i).1 :=
            Finset.sum_congr rfl fun i _ => hfr_mod (k * i.1)
        _ = ∑ i : Fin (m / 2), fr ^ i.1 := Fintype.sum_bijective perm hperm_bij _ _ (fun _ => rfl)
    -- Raise h⁻¹ * p₀ * h = p₀^k * e₁ to power m/2: b⁻¹ = b^k * ofE(σ e₁) = b⁻¹ * ofE(σ e₁) ⇒ σ e₁ = 0!
    have hσ_e1 : σ (S.toE e₁) = 0 := by
      have hbk : b ^ k = b⁻¹ := by
        have hdiv := Nat.div_add_mod k 4
        have hb3 : b ^ 3 = b⁻¹ := mul_left_cancel (a := b) (by rw [← pow_succ', hb4, mul_inv_cancel])
        rw [← hdiv, hk_mod4, pow_add, pow_mul, hb4, one_pow, one_mul, hb3]
      have h1 : b⁻¹ = b⁻¹ * (S.ofE (σ (S.toE e₁))).1 := by
        calc b⁻¹ = h⁻¹ * b * h := hb_h.symm
          _ = (h⁻¹ * p₀ * h) ^ (m / 2) := (conj_pow_eq h p₀ (m / 2)).symm
          _ = (p₀ ^ k * e₁.1) ^ (m / 2) := by rw [hhp₀]
          _ = p₀ ^ (k * (m / 2)) * (S.ofE (σ (S.toE e₁))).1 := by rw [hpow_pe (m / 2), hsum_k]
          _ = b ^ k * (S.ofE (σ (S.toE e₁))).1 := by rw [mul_comm k, pow_mul]
          _ = b⁻¹ * (S.ofE (σ (S.toE e₁))).1 := by rw [hbk]
      have h2 : (S.ofE (σ (S.toE e₁))).1 = 1 := mul_left_cancel (a := b⁻¹) (by rw [mul_one]; exact h1.symm)
      exact S.ofE_injective ((Subtype.ext h2).trans S.ofE_zero.symm)
    have he1_in_rangeX : S.toE e₁ ∈ LinearMap.range X := hkerσ ▸ hσ_e1
    -- Since range(fr^k - 1) = range X, pick e with (fr^k - 1)(e) = toE e₁!
    have hrange_k_eq : LinearMap.range (fr ^ k - 1) = LinearMap.range X := by
      have hle : LinearMap.range (fr ^ k - 1) ≤ LinearMap.range X := by
        rintro _ ⟨x, rfl⟩
        have hfac : ∀ a : ℕ, (fr ^ a - 1) x ∈ LinearMap.range X := fun a => by
          induction a with
          | zero => simp
          | succ a ih =>
            have h1 : (fr ^ (a + 1) - 1) x = X ((fr ^ a) x) + (fr ^ a - 1) x := by
              simp only [LinearMap.sub_apply, Module.End.one_apply, X, pow_succ', Module.End.mul_apply]; abel
            rw [h1]; exact Submodule.add_mem _ ⟨_, rfl⟩ ih
        exact hfac k
      have hker_le : LinearMap.ker (fr ^ k - 1) ≤ LinearMap.ker X := by
        intro x hx
        have hfx : (fr ^ k) x = x := sub_eq_zero.mp hx
        have hpow_fix : ∀ a : ℕ, (fr ^ (k * a)) x = x := fun a => by
          induction a with
          | zero => simp
          | succ a ih => rw [mul_add, mul_one, pow_add, Module.End.mul_apply, hfx, ih]
        have hkk : (fr ^ (k * k)) x = x := hpow_fix k
        have hrm2_x : (fr ^ m) x = x := by
          rw [← hm_even, mul_comm, pow_mul, hfr_m2, one_pow]; rfl
        obtain ⟨q, hq⟩ := hm_dvd_k2
        have hkk_eq : k * k = 1 + m * q := by
          have : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
          omega
        rw [hkk_eq, pow_add, pow_mul, Module.End.mul_apply] at hkk
        have hq_fix : ∀ q' : ℕ, ((fr ^ m) ^ q') x = x := fun q' => by
          induction q' with
          | zero => rfl
          | succ q' ih => rw [pow_succ', Module.End.mul_apply, ih, hrm2_x]
        rw [hq_fix q] at hkk
        exact sub_eq_zero.mpr (by simpa using hkk)
      have hker_ge : LinearMap.ker X ≤ LinearMap.ker (fr ^ k - 1) := by
        intro x hx
        have hfx : fr x = x := sub_eq_zero.mp hx
        have : ∀ a : ℕ, (fr ^ a) x = x := fun a => by
          induction a with | zero => simp | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, hfx]
        exact sub_eq_zero.mpr (this k)
      have hker_eq : LinearMap.ker (fr ^ k - 1) = LinearMap.ker X := le_antisymm hker_le hker_ge
      have hrn1 := LinearMap.finrank_range_add_finrank_ker (fr ^ k - 1)
      have hrn2 := LinearMap.finrank_range_add_finrank_ker X
      rw [hker_eq] at hrn1
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    obtain ⟨e, he_eq⟩ : S.toE e₁ ∈ LinearMap.range (fr ^ k - 1) := hrange_k_eq ▸ he1_in_rangeX
    let h' : P := h * (S.ofE e).1
    have hh'_mk : (h' : P ⧸ S.E) = t := by
      dsimp only [h']; rw [QuotientGroup.mk_mul, hh_mk, (QuotientGroup.eq_one_iff _).mpr (S.ofE e).2, mul_one]
    have hh'_p₀ : h'⁻¹ * p₀ * h' = p₀ ^ k := by
      have he_inv : (S.ofE e).1⁻¹ = (S.ofE e).1 :=
        mul_left_cancel (a := (S.ofE e).1) (by rw [mul_inv_cancel, ← sq, S.hexp _ (S.ofE e).2])
      have hconj_e : (p₀ ^ k)⁻¹ * (S.ofE e).1 * p₀ ^ k = (S.ofE ((fr ^ k) e)).1 := by
        rw [hfr_pow k, ← hp₀_mk, ← QuotientGroup.mk_pow, S.conjRep_act_mk, S.ofE_toE]
      have hprod1 : (S.ofE ((fr ^ k) e)).1 * (e₁.1 * (S.ofE e).1) = 1 := by
        have hsum0 : (fr ^ k) e + (S.toE e₁ + e) = 0 := by
          have h1 : (fr ^ k) e - e = S.toE e₁ := he_eq
          rw [char2_sub_eq_add] at h1
          calc (fr ^ k) e + (S.toE e₁ + e) = (fr ^ k) e + (((fr ^ k) e + e) + e) := by rw [← h1]
            _ = ((fr ^ k) e + (fr ^ k) e) + (e + e) := by abel
            _ = 0 := by rw [char2_add_self, char2_add_self, add_zero]
        have := congrArg (fun x => (S.ofE x).1) hsum0
        rw [S.ofE_add, S.ofE_add, S.ofE_toE, S.ofE_zero] at this
        exact this
      dsimp only [h']
      calc (h * (S.ofE e).1)⁻¹ * p₀ * (h * (S.ofE e).1)
          = (S.ofE e).1⁻¹ * (h⁻¹ * p₀ * h) * (S.ofE e).1 := by group
        _ = (S.ofE e).1 * (p₀ ^ k * e₁.1) * (S.ofE e).1 := by rw [he_inv, hhp₀]
        _ = p₀ ^ k * (((p₀ ^ k)⁻¹ * (S.ofE e).1 * p₀ ^ k) * (e₁.1 * (S.ofE e).1)) := by group
        _ = p₀ ^ k * 1 := by rw [hconj_e, hprod1]
        _ = p₀ ^ k := mul_one _
    -- Write h'^2 = p₀^l * e₀ (e₀ ∈ E), conjugate p₀ by h'^2 to get X(e₀) ∈ V = ker X ⇒ e₀ ∈ W!
    have he0_mem : (p₀ ^ l)⁻¹ * h' ^ 2 ∈ S.E := by
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
        hp₀_mk, hh'_mk, ht_sq, inv_mul_cancel]
    let e₀ : S.E := ⟨(p₀ ^ l)⁻¹ * h' ^ 2, he0_mem⟩
    have hh'2 : h' ^ 2 = p₀ ^ l * e₀.1 := by dsimp only [e₀]; group
    have he0_in_W : S.toE e₀ ∈ S.conjRep.commSub := by
      rw [← hrangeX_eq_W]
      apply hker2_le hdim_ge3
      change X (X (S.toE e₀)) = 0
      rw [← LinearMap.mem_ker, hkerX]
      -- Compute p₀⁻¹ * e₀⁻¹ * p₀ * e₀ = p₀^(k^2 - 1) ∈ V!
      have hp₀_m : p₀ ^ m = v.1 := by rw [← hm_even, mul_comm, pow_mul]; exact hb2
      have hconj1 : (h' ^ 2)⁻¹ * p₀ * h' ^ 2 = p₀ ^ (k * k) := by
        calc (h' ^ 2)⁻¹ * p₀ * h' ^ 2 = h'⁻¹ * (h'⁻¹ * p₀ * h') * h' := by rw [sq]; group
          _ = h'⁻¹ * p₀ ^ k * h' := by rw [hh'_p₀]
          _ = (h'⁻¹ * p₀ * h') ^ k := (conj_pow_eq h' p₀ k).symm
          _ = (p₀ ^ k) ^ k := by rw [hh'_p₀]
          _ = p₀ ^ (k * k) := (pow_mul p₀ k k).symm
      have hconj2 : (h' ^ 2)⁻¹ * p₀ * h' ^ 2 = p₀ * (S.ofE (X (S.toE e₀))).1 := by
        have he0_inv : e₀.1⁻¹ = e₀.1 := mul_left_cancel (a := e₀.1) (by rw [mul_inv_cancel, ← sq, S.hexp _ e₀.2])
        have hpl_comm : (p₀ ^ l)⁻¹ * p₀ * p₀ ^ l = p₀ := by
          have hc := ((Commute.refl p₀).pow_left l).eq
          calc (p₀ ^ l)⁻¹ * p₀ * p₀ ^ l = (p₀ ^ l)⁻¹ * (p₀ ^ l * p₀) := by rw [mul_assoc, ← hc]
            _ = p₀ := by group
        have hXe0 : (S.ofE (X (S.toE e₀))).1 = p₀⁻¹ * e₀.1 * p₀ * e₀.1 := by
          have h1 : X (S.toE e₀) = S.conjRep.act r (S.toE e₀) + S.toE e₀ := by
            change S.conjRep.act r (S.toE e₀) - S.toE e₀ = _; exact char2_sub_eq_add _ _
          rw [h1, S.ofE_add, Subgroup.coe_mul, ← hp₀_mk, S.conjRep_act_mk, S.ofE_toE, S.ofE_toE]
        calc (h' ^ 2)⁻¹ * p₀ * h' ^ 2 = e₀.1⁻¹ * ((p₀ ^ l)⁻¹ * p₀ * p₀ ^ l) * e₀.1 := by rw [hh'2]; group
          _ = e₀.1 * p₀ * e₀.1 := by rw [hpl_comm, he0_inv]
          _ = p₀ * (p₀⁻¹ * e₀.1 * p₀ * e₀.1) := by group
          _ = p₀ * (S.ofE (X (S.toE e₀))).1 := by rw [hXe0]
      obtain ⟨q, hq⟩ := hm_dvd_k2
      have hkk_eq : k * k = 1 + m * q := by have : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega); omega
      have hv_eq : (S.ofE (X (S.toE e₀))).1 = v.1 ^ q := by
        apply mul_left_cancel (a := p₀)
        rw [← hconj2, hconj1, hkk_eq, pow_add, pow_one, pow_mul, hp₀_m]
      have hmemV : (S.ofE (X (S.toE e₀))).1 ∈ S.V := by rw [hv_eq]; exact S.V.pow_mem v.2 q
      exact (S.mem_fixed_conjRep_iff _).mpr hmemV.1
    -- Build Wsub < S.E (normal in P, containing v and e₀) and H = {p₀^i * h'^ε * w | i < m, ε < 2, w ∈ Wsub}!
    let Wsub : Subgroup P :=
      { carrier := {x : P | ∃ hx : x ∈ S.E, S.toE ⟨x, hx⟩ ∈ S.conjRep.commSub}
        one_mem' := ⟨S.E.one_mem, by rw [show (⟨1, S.E.one_mem⟩ : S.E) = 1 from rfl, S.toE_one]; exact Submodule.zero_mem _⟩
        mul_mem' := by
          rintro a b ⟨ha, haW⟩ ⟨hb, hbW⟩
          refine ⟨S.E.mul_mem ha hb, ?_⟩
          have : (⟨a * b, S.E.mul_mem ha hb⟩ : S.E) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [this, S.toE_mul]; exact Submodule.add_mem _ haW hbW
        inv_mem' := by
          rintro a ⟨ha, haW⟩
          refine ⟨S.E.inv_mem ha, ?_⟩
          have hinv : a⁻¹ = a := mul_left_cancel (a := a) (by rw [mul_inv_cancel, ← sq, S.hexp a ha])
          have : (⟨a⁻¹, S.E.inv_mem ha⟩ : S.E) = ⟨a, ha⟩ := Subtype.ext hinv
          rw [this]; exact haW }
    have hWsub_norm : Wsub.Normal := by
      constructor; rintro x ⟨hxE, hxW⟩ g
      refine ⟨S.hnorm.conj_mem x hxE g, ?_⟩
      have h1 : S.toE ⟨g * x * g⁻¹, S.hnorm.conj_mem x hxE g⟩ =
          S.conjRep.act (g⁻¹ : P ⧸ S.E) (S.toE ⟨x, hxE⟩) := by
        rw [← QuotientGroup.mk_inv, S.conjRep_act_mk]; apply congrArg S.toE; ext; simp [S.ofE_toE]
      rw [h1]; exact S.conjRep.commSub_isInv _ _ hxW
    obtain ⟨hVW, _, _, _, _⟩ := S.transfer_lemmas hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU
    have hp₀_m_W : p₀ ^ m ∈ Wsub := by
      have hp₀_m : p₀ ^ m = v.1 := by rw [← hm_even, mul_comm, pow_mul]; exact hb2
      rw [hp₀_m]; exact ⟨v.2.2, hVW ((S.mem_fixed_conjRep_iff _).mpr v.2.1)⟩
    have he0_W : e₀.1 ∈ Wsub := ⟨e₀.2, he0_in_W⟩
    have hp₀_red : ∀ a : ℕ, ∃ (i : Fin m) (w : P), w ∈ Wsub ∧ p₀ ^ a = p₀ ^ i.1 * w := fun a => by
      have hdiv := Nat.div_add_mod a m
      refine ⟨⟨a % m, Nat.mod_lt _ (by omega)⟩, (p₀ ^ m) ^ (a / m), Wsub.pow_mem hp₀_m_W _, ?_⟩
      conv_lhs => rw [← hdiv, add_comm, pow_add, pow_mul]
    have hmul_H : ∀ (i₁ i₂ : Fin m) (b₁ b₂ : Fin 2) (w₁ w₂ : P), w₁ ∈ Wsub → w₂ ∈ Wsub →
        ∃ (i₃ : Fin m) (b₃ : Fin 2) (w₃ : P), w₃ ∈ Wsub ∧
          (p₀ ^ i₁.1 * h' ^ b₁.1 * w₁) * (p₀ ^ i₂.1 * h' ^ b₂.1 * w₂) = p₀ ^ i₃.1 * h' ^ b₃.1 * w₃ := by
      intro i₁ i₂ b₁ b₂ w₁ w₂ hw₁ hw₂
      -- Pull w₁ past p₀^i₂ * h'^b₂ into Wsub (since Wsub.Normal)!
      have hw1' : (p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1) ∈ Wsub := by
        have := hWsub_norm.conj_mem w₁ hw₁ (p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹; simpa [mul_assoc] using this
      -- Commute h'^b₁ past p₀^i₂ using h'⁻¹ * p₀ * h' = p₀^k ⇒ h' * p₀ = p₀^(k') * h' (since k^2 ≡ 1 mod m)!
      have hh'_p₀_left : h' * p₀ = p₀ ^ k * h' * ((p₀ ^ m) ^ ((k * k - 1) / m))⁻¹ := by
        obtain ⟨q, hq⟩ := hm_dvd_k2
        have hkk : k * k = 1 + m * q := by have : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega); omega
        have hq_eq : (k * k - 1) / m = q := by
          rw [show k * k - 1 = m * q by omega, Nat.mul_div_cancel_left _ (by omega)]
        rw [hq_eq]
        have h1 : h'⁻¹ * p₀ ^ k * h' = p₀ ^ (k * k) := by
          rw [← conj_pow_eq, hh'_p₀, ← pow_mul]
        have h2 : p₀ ^ (k * k) = p₀ * (p₀ ^ m) ^ q := by rw [hkk, pow_add, pow_one, pow_mul]
        have h3 : h' * (p₀ * (p₀ ^ m) ^ q) = p₀ ^ k * h' := by
          calc h' * (p₀ * (p₀ ^ m) ^ q) = h' * (h'⁻¹ * p₀ ^ k * h') := by rw [← h2, ← h1]
            _ = p₀ ^ k * h' := by group
        have hc : (p₀ ^ m) ^ q ∈ S.Z := by
          have hp₀_m : p₀ ^ m = v.1 := by rw [← hm_even, mul_comm, pow_mul]; exact hb2
          rw [hp₀_m]; exact S.Z.pow_mem v.2.1 q
        calc h' * p₀ = h' * (p₀ * (p₀ ^ m) ^ q) * ((p₀ ^ m) ^ q)⁻¹ := by group
          _ = p₀ ^ k * h' * ((p₀ ^ m) ^ q)⁻¹ := by rw [h3]
      have hcomm_hp : ∀ a : ℕ, ∃ w ∈ Wsub, h' ^ b₁.1 * p₀ ^ a = p₀ ^ (if b₁.1 = 0 then a else k * a) * h' ^ b₁.1 * w := by
        intro a; fin_cases b₁
        · exact ⟨1, Wsub.one_mem, by simp⟩
        · simp only [Fin.mk_one, Fin.val_one, pow_one, one_ne_zero, ↓reduceIte]
          induction a with
          | zero => exact ⟨1, Wsub.one_mem, by simp⟩
          | succ a ih =>
            obtain ⟨wa, hwa, heqa⟩ := ih
            let wc := ((p₀ ^ m) ^ ((k * k - 1) / m))⁻¹
            have hwc : wc ∈ Wsub := Wsub.inv_mem (Wsub.pow_mem hp₀_m_W _)
            have hwa' : p₀⁻¹ * wa * p₀ ∈ Wsub := by
              have := hWsub_norm.conj_mem wa hwa p₀⁻¹; simpa [mul_assoc] using this
            have hwc' : wc * (p₀⁻¹ * wa * p₀) ∈ Wsub := Wsub.mul_mem hwc hwa'
            refine ⟨wc * (p₀⁻¹ * wa * p₀), hwc', ?_⟩
            calc h' * p₀ ^ (a + 1) = (h' * p₀ ^ a) * p₀ := by rw [pow_succ]; group
              _ = (p₀ ^ (k * a) * h' * wa) * p₀ := by rw [heqa]
              _ = p₀ ^ (k * a) * (h' * p₀) * (p₀⁻¹ * wa * p₀) := by group
              _ = p₀ ^ (k * a) * (p₀ ^ k * h' * wc) * (p₀⁻¹ * wa * p₀) := by dsimp only [wc]; rw [hh'_p₀_left]
              _ = p₀ ^ (k * (a + 1)) * h' * (wc * (p₀⁻¹ * wa * p₀)) := by
                  rw [show k * (a + 1) = k * a + k by ring, pow_add]; group
      obtain ⟨w_hp, hw_hp, h_hp⟩ := hcomm_hp i₂.1
      have hw_hp' : (h' ^ b₂.1)⁻¹ * w_hp * h' ^ b₂.1 ∈ Wsub := by
        have := hWsub_norm.conj_mem w_hp hw_hp (h' ^ b₂.1)⁻¹; simpa [mul_assoc] using this
      -- Now simplify h'^b₁ * h'^b₂ (either 1, h', or h'^2 = p₀^l * e₀)!
      have hhb : ∃ (dl : ℕ) (b₃ : Fin 2) (wh : P), wh ∈ Wsub ∧ h' ^ b₁.1 * h' ^ b₂.1 = p₀ ^ dl * h' ^ b₃.1 * wh := by
        fin_cases b₁ <;> fin_cases b₂
        · exact ⟨0, 0, 1, Wsub.one_mem, by simp⟩
        · exact ⟨0, 1, 1, Wsub.one_mem, by simp⟩
        · exact ⟨0, 1, 1, Wsub.one_mem, by simp⟩
        · exact ⟨l, 0, e₀.1, he0_W, by simp [← sq, hh'2]⟩
      obtain ⟨dl, b₃, wh, hwh, hhb_eq⟩ := hhb
      obtain ⟨i₃, wr, hwr, hred⟩ := hp₀_red (i₁.1 + (if b₁.1 = 0 then i₂.1 else k * i₂.1) + dl)
      have hwr' : (h' ^ b₃.1)⁻¹ * wr * h' ^ b₃.1 ∈ Wsub := by
        have := hWsub_norm.conj_mem wr hwr (h' ^ b₃.1)⁻¹; simpa [mul_assoc] using this
      refine ⟨i₃, b₃, ((h' ^ b₃.1)⁻¹ * wr * h' ^ b₃.1) * wh * ((h' ^ b₂.1)⁻¹ * w_hp * h' ^ b₂.1) *
          (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂),
        Wsub.mul_mem (Wsub.mul_mem (Wsub.mul_mem hwr' hwh) hw_hp') (Wsub.mul_mem hw1' hw₂), ?_⟩
      calc (p₀ ^ i₁.1 * h' ^ b₁.1 * w₁) * (p₀ ^ i₂.1 * h' ^ b₂.1 * w₂)
          = p₀ ^ i₁.1 * (h' ^ b₁.1 * p₀ ^ i₂.1) * h' ^ b₂.1 *
              (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂) := by group
        _ = p₀ ^ i₁.1 * (p₀ ^ (if b₁.1 = 0 then i₂.1 else k * i₂.1) * h' ^ b₁.1 * w_hp) * h' ^ b₂.1 *
              (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂) := by rw [h_hp]
        _ = (p₀ ^ i₁.1 * p₀ ^ (if b₁.1 = 0 then i₂.1 else k * i₂.1)) * (h' ^ b₁.1 * h' ^ b₂.1) *
              ((h' ^ b₂.1)⁻¹ * w_hp * h' ^ b₂.1) *
              (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂) := by group
        _ = (p₀ ^ (i₁.1 + (if b₁.1 = 0 then i₂.1 else k * i₂.1) + dl)) * h' ^ b₃.1 * wh *
              ((h' ^ b₂.1)⁻¹ * w_hp * h' ^ b₂.1) *
              (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂) := by
              rw [hhb_eq, pow_add, pow_add]; group
        _ = (p₀ ^ i₃.1 * wr) * h' ^ b₃.1 * wh * ((h' ^ b₂.1)⁻¹ * w_hp * h' ^ b₂.1) *
              (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂) := by rw [hred]
        _ = p₀ ^ i₃.1 * h' ^ b₃.1 *
              (((h' ^ b₃.1)⁻¹ * wr * h' ^ b₃.1) * wh * ((h' ^ b₂.1)⁻¹ * w_hp * h' ^ b₂.1) *
                (((p₀ ^ i₂.1 * h' ^ b₂.1)⁻¹ * w₁ * (p₀ ^ i₂.1 * h' ^ b₂.1)) * w₂)) := by group
    let Hsubmon : Submonoid P :=
      { carrier := {x : P | ∃ (i : Fin m) (b : Fin 2) (w : P), w ∈ Wsub ∧ x = p₀ ^ i.1 * h' ^ b.1 * w}
        one_mem' := ⟨⟨0, by omega⟩, 0, 1, Wsub.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨i₁, b₁, w₁, hw₁, rfl⟩ ⟨i₂, b₂, w₂, hw₂, rfl⟩
          exact hmul_H i₁ i₂ b₁ b₂ w₁ w₂ hw₁ hw₂ }
    let H : Subgroup P :=
      { toSubmonoid := Hsubmon
        inv_mem' := fun {x} hx => by
          have hpos : 0 < orderOf x := orderOf_pos x
          have hinv : x⁻¹ = x ^ (orderOf x - 1) := mul_left_cancel (a := x) (by
            rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one])
          rw [hinv]; exact Hsubmon.pow_mem hx _ }
    have hH_card_le : Nat.card H ≤ 2 * m * Nat.card Wsub := by
      let f : (Fin m × Fin 2) × Wsub → H := fun q =>
        ⟨p₀ ^ q.1.1.1 * h' ^ q.1.2.1 * q.2.1, ⟨q.1.1, q.1.2, q.2.1, q.2.2, rfl⟩⟩
      have hf_surj : Function.Surjective f := by
        rintro ⟨_, ⟨i, b, w, hw, rfl⟩⟩; exact ⟨((i, b), ⟨w, hw⟩), rfl⟩
      have : Fintype H := Fintype.ofFinite _
      have : Fintype Wsub := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hle := Fintype.card_le_of_surjective f hf_surj
      simp only [Fintype.card_prod, Fintype.card_fin] at hle
      rwa [mul_comm m 2] at hle
    have hG_card : Nat.card (P ⧸ S.E) = 2 * m := by
      let R := Subgroup.zpowers r
      have hR_card : Nat.card R = m := by rw [Nat.card_zpowers, hr_ord]
      have hR_idx : Nat.card ((P ⧸ S.E) ⧸ R) = 2 := by
        let f : Fin 2 → ((P ⧸ S.E) ⧸ R) := fun b => if b.1 = 0 then QuotientGroup.mk 1 else QuotientGroup.mk t
        have hbij : Function.Bijective f := by
          refine ⟨fun a b hab => ?_, fun q => ?_⟩
          · fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
            · exact absurd (by simpa using QuotientGroup.eq.mp hab) ht_notR
            · exact absurd (by simpa using QuotientGroup.eq.mp hab.symm) ht_notR
          · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
            rcases hG_cov g with hgR | htgR
            · exact ⟨0, by simp [f]; exact QuotientGroup.eq.mpr (by simpa using hgR)⟩
            · exact ⟨1, by simp [f]; exact QuotientGroup.eq.mpr htgR⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hbij)]; simp
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup R
      rw [hR_idx, hR_card] at hlag; exact hlag
    have hWsub_lt_E : Nat.card Wsub < Nat.card S.E := by
      have hW_lt : S.conjRep.commSub < ⊤ := by
        rw [← hrangeX_eq_W]
        exact lt_top_iff_ne_top.mpr fun htop => by
          have := hdims 1 (by omega); rw [pow_one, htop, finrank_top] at this; omega
      have hW_card : Nat.card Wsub = Nat.card S.conjRep.commSub :=
        Nat.card_congr
          { toFun := fun x => ⟨S.toE ⟨x.1, x.2.1⟩, x.2.2⟩
            invFun := fun y => ⟨(S.ofE y.1).1, (S.ofE y.1).2, by rw [S.toE_ofE]; exact y.2⟩
            left_inv := fun x => Subtype.ext (by simp [S.ofE_toE])
            right_inv := fun y => Subtype.ext (by simp [S.toE_ofE]) }
      have hE_card : Nat.card S.E = Nat.card (EMod S) :=
        Nat.card_congr { toFun := S.toE, invFun := S.ofE, left_inv := S.ofE_toE, right_inv := S.toE_ofE }
      rw [hW_card, hE_card]
      have : Fintype (EMod S) := Fintype.ofFinite _
      have : Fintype S.conjRep.commSub := Fintype.ofFinite _
      have hc1 : Fintype.card S.conjRep.commSub = 2 ^ Module.finrank (ZMod 2) S.conjRep.commSub := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      have hc2 : Fintype.card (EMod S) = 2 ^ Module.finrank (ZMod 2) (EMod S) := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc1, hc2]
      apply Nat.pow_lt_pow_right (by norm_num)
      rw [← hrangeX_eq_W]; have := hdims 1 (by omega); rw [pow_one] at this; omega
    have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
      have hP_card := Subgroup.card_eq_card_quotient_mul_card_subgroup S.E
      rw [hG_card] at hP_card
      have h1 : Nat.card H = Nat.card P := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
      have hpos : 0 < 2 * m := by omega
      have hlt := Nat.mul_lt_mul_of_pos_left hWsub_lt_E hpos
      omega
    have hHE : H ⊔ S.E = ⊤ := by
      rw [eq_top_iff]; intro g _
      have hp₀H : p₀ ∈ H := ⟨⟨1, by omega⟩, 0, 1, Wsub.one_mem, by simp⟩
      have hh'H : h' ∈ H := ⟨⟨0, by omega⟩, 1, 1, Wsub.one_mem, by simp⟩
      rcases hG_cov (g : P ⧸ S.E) with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hq : ((p₀ ^ a : P) : P ⧸ S.E) = (g : P ⧸ S.E) := by rw [QuotientGroup.mk_zpow, hp₀_mk]; exact ha
        have he : (p₀ ^ a)⁻¹ * g ∈ S.E := QuotientGroup.eq.mp hq
        have : g = p₀ ^ a * ((p₀ ^ a)⁻¹ * g) := by group
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (H.zpow_mem hp₀H a)) (Subgroup.mem_sup_right he)
      · have hq : ((h' * p₀ ^ a : P) : P ⧸ S.E) = (g : P ⧸ S.E) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, hh'_mk, hp₀_mk]
          have ha' : r ^ a = t⁻¹ * (g : P ⧸ S.E) := ha; rw [ha']; group
        have he : (h' * p₀ ^ a)⁻¹ * g ∈ S.E := QuotientGroup.eq.mp hq
        have : g = (h' * p₀ ^ a) * ((h' * p₀ ^ a)⁻¹ * g) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (H.mul_mem hh'H (H.zpow_mem hp₀H a)))
          (Subgroup.mem_sup_right he)
    exact S.lemma_supplement hP hsat hD_gt hb_le H hH_lt hHE

/-! ### Theorem B: Berkovich's Conjecture for `p = 2` -/

/-- Theorem B (`berkovich_two`): Every finite nonabelian `2`-group admits a noninner
    automorphism of exact order `2`. -/
theorem berkovich_two {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (hnc : ¬ ∀ a b : P, a * b = b * a) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S⟩ := exists_max_elem_abelian 2 P
  by_cases hsat : S.IsSaturated
  · by_cases hb_pos : 0 < bVal S.conjRep
    · exact S.prop_invertcase hP hsat hb_pos
    · have hb_le : bVal S.conjRep ≤ 0 := by omega
      by_cases hDE : S.D = S.E
      · exact S.prop_split_two hP hnc hsat hDE
      · have hD_gt : S.E < S.D := lt_of_le_of_ne S.E_le_D (Ne.symm hDE)
        by_cases h4 : ∃ K : Subgroup (P ⧸ S.E), K.Normal ∧ Nat.card K = 4 ∧ ∀ k ∈ K, k ^ 2 = 1
        · obtain ⟨K, hKn, hKc, hKe⟩ := h4
          exact S.prop_four hP hsat hD_gt hb_le K hKn hKc hKe
        · push Not at h4
          have hno4 : ∀ K : Subgroup (P ⧸ S.E), K.Normal → Nat.card K = 4 → (∀ k ∈ K, k ^ 2 = 1) → False := by
            intro K hKn hKc hKe; obtain ⟨k, hkK, hk2⟩ := h4 K hKn hKc; exact hk2 (hKe k hkK)
          obtain ⟨_, _, _, _, _, hz1, hG_nc, ⟨U, hU_S, hU_cent, hU_card, hbU, hN_Y, hN_pow, _⟩⟩ :=
            S.prop_structure hP hsat hD_gt hb_le
          rcases classify_twoGroup_no_normal_four (hP.to_quotient S.E) hG_nc hno4 with
            ⟨hQ8_card, hQ8_cyc⟩ | ⟨m, k, l, r, t, ⟨j, hj3, rfl⟩, hr_ord, ht_notR, hG_cov, ht_act, ht_sq, hkl⟩
          · exact S.lemma_support_Q8 hP hsat hD_gt hb_le hQ8_card hQ8_cyc
          · rcases hkl with ⟨rfl, rfl⟩ | hkl_qsd
            · exact S.lemma_support_dihedral hP hsat hD_gt hb_le (2 ^ j) r t ⟨j, hj3, rfl⟩
                hr_ord ht_notR hG_cov ht_act (by simpa using ht_sq)
            · -- Q_{2m} or SD_{2m}: let R = ⟨r⟩; dim E^R ∈ {1, 2}!
              let R := Subgroup.zpowers r
              have hR_cyc : IsCyclic R := ⟨⟨⟨r, Subgroup.mem_zpowers r⟩, fun ⟨_, ⟨a, ha⟩⟩ => ⟨a, Subtype.ext ha⟩⟩⟩
              have hR_idx : Nat.card ((P ⧸ S.E) ⧸ R) = 2 := by
                let f : Fin 2 → ((P ⧸ S.E) ⧸ R) := fun b => if b.1 = 0 then QuotientGroup.mk 1 else QuotientGroup.mk t
                have hbij : Function.Bijective f := by
                  refine ⟨fun a b hab => ?_, fun q => ?_⟩
                  · fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
                    · exact absurd (by simpa using QuotientGroup.eq.mp hab) ht_notR
                    · exact absurd (by simpa using QuotientGroup.eq.mp hab.symm) ht_notR
                  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
                    rcases hG_cov g with hgR | htgR
                    · exact ⟨0, by simp [f]; exact QuotientGroup.eq.mpr (by simpa using hgR)⟩
                    · exact ⟨1, by simp [f]; exact QuotientGroup.eq.mpr htgR⟩
                rw [← Nat.card_congr (Equiv.ofBijective f hbij)]; simp
              have hR_norm : R.Normal := by
                constructor; rintro _ ⟨a, rfl⟩ g
                have ht_conj : t⁻¹ * r * t = r ^ k := ht_act
                have ht_conj' : t * r * t⁻¹ = r ^ k := by
                  have h1 : (t ^ 2)⁻¹ * r * t ^ 2 = r := by
                    rw [ht_sq]; have hc := ((Commute.refl r).pow_left l).eq
                    calc (r ^ l)⁻¹ * r * r ^ l = (r ^ l)⁻¹ * (r ^ l * r) := by rw [mul_assoc, ← hc]
                      _ = r := by group
                  have h2 : t ^ 2 * r * (t ^ 2)⁻¹ = r := by
                    calc t ^ 2 * r * (t ^ 2)⁻¹ = t ^ 2 * ((t ^ 2)⁻¹ * r * t ^ 2) * (t ^ 2)⁻¹ := by rw [h1]
                      _ = r := by group
                  calc t * r * t⁻¹ = t ^ 2 * (t⁻¹ * r * t) * (t ^ 2)⁻¹ := by rw [sq]; group
                    _ = t ^ 2 * r ^ k * (t ^ 2)⁻¹ := by rw [ht_conj]
                    _ = (t ^ 2 * r * (t ^ 2)⁻¹) ^ k := by
                        have := conj_pow_eq (t ^ 2)⁻¹ r k; simpa using this.symm
                    _ = r ^ k := by rw [h2]
                rcases hG_cov g with ⟨z, hz⟩ | ⟨z, hz⟩
                · rw [← hz]; change r ^ z * r ^ a * (r ^ z)⁻¹ ∈ R
                  exact R.mul_mem (R.mul_mem ⟨z, rfl⟩ ⟨a, rfl⟩) (R.inv_mem ⟨z, rfl⟩)
                · have hz' : r ^ z = t⁻¹ * g := hz
                  have hg_eq : g = t * r ^ z := by rw [hz']; group
                  have hr_comm : r ^ z * r ^ a * (r ^ z)⁻¹ = r ^ a := by
                    rw [← zpow_neg, ← zpow_add, ← zpow_add]; simp
                  have hcz := conj_zpow_eq t⁻¹ r a; simp only [inv_inv] at hcz
                  change g * r ^ a * g⁻¹ ∈ R
                  rw [hg_eq]
                  have h3 : (t * r ^ z) * r ^ a * (t * r ^ z)⁻¹ = t * (r ^ z * r ^ a * (r ^ z)⁻¹) * t⁻¹ := by group
                  rw [h3, hr_comm, ← hcz, ht_conj', ← zpow_natCast, ← zpow_mul]
                  exact ⟨(k : ℤ) * a, rfl⟩
              -- Bound dim E^R ≤ 2 via rank-nullity on (act t - 1) : E^R → V!
              let ER := (S.conjRep.restrict R).fixed
              have hV_le_ER : S.conjRep.fixed ≤ ER := fun m hm x => hm x.1
              have hER_le2 : Module.finrank (ZMod 2) ER ≤ 2 := by
                have ht2R : t ^ 2 ∈ R := by rw [ht_sq]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _
                have hER_inv : S.conjRep.IsInv ER := fun g m hm x => by
                  have hconj : g * x.1 * g⁻¹ ∈ R := hR_norm.conj_mem x.1 x.2 g
                  have h1 := hm ⟨g * x.1 * g⁻¹, hconj⟩
                  change S.conjRep.act (g * x.1 * g⁻¹) m = m at h1
                  calc S.conjRep.act x.1 (S.conjRep.act g m) = S.conjRep.act ((g * x.1 * g⁻¹) * g) m := by
                        rw [← S.conjRep.act_mul_apply]; congr 1; group
                    _ = S.conjRep.act g (S.conjRep.act (g * x.1 * g⁻¹) m) := S.conjRep.act_mul_apply _ _ _
                    _ = S.conjRep.act g m := by rw [h1]
                let τ : ER →ₗ[ZMod 2] S.conjRep.fixed :=
                  { toFun := fun m => ⟨S.conjRep.act t m.1 - m.1, fun g => by
                      have ht_fix : S.conjRep.act t (S.conjRep.act t m.1 - m.1) = S.conjRep.act t m.1 - m.1 := by
                        have htm2 : S.conjRep.act (t ^ 2) m.1 = m.1 := m.2 ⟨t ^ 2, ht2R⟩
                        rw [map_sub, ← S.conjRep.act_mul_apply, ← sq, htm2,
                          char2_sub_eq_add, char2_sub_eq_add, add_comm]
                      have hr_fix : ∀ x ∈ R, S.conjRep.act x (S.conjRep.act t m.1 - m.1) = S.conjRep.act t m.1 - m.1 :=
                        fun x hx => (ER.sub_mem (hER_inv t m.1 m.2) m.2) ⟨x, hx⟩
                      rcases hG_cov g with hgR | htgR
                      · exact hr_fix g hgR
                      · have : g = t * (t⁻¹ * g) := by group
                        rw [this, S.conjRep.act_mul_apply, ht_fix, hr_fix _ htgR]⟩
                    map_add' := fun a b => Subtype.ext (by simp [map_add]; abel)
                    map_smul' := fun c a => Subtype.ext (by simp [map_smul, smul_sub]) }
                have hker_le : Module.finrank (ZMod 2) (LinearMap.ker τ) ≤ 1 := by
                  let emb : LinearMap.ker τ →ₗ[ZMod 2] S.conjRep.fixed :=
                    { toFun := fun m => ⟨m.1.1, fun g => by
                        have ht_m : S.conjRep.act t m.1.1 = m.1.1 := sub_eq_zero.mp (congrArg Subtype.val m.2)
                        rcases hG_cov g with hgR | htgR
                        · exact m.1.2 ⟨g, hgR⟩
                        · have : g = t * (t⁻¹ * g) := by group
                          rw [this, S.conjRep.act_mul_apply, ht_m]; exact m.1.2 ⟨t⁻¹ * g, htgR⟩⟩
                      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
                  rw [← hz1]
                  exact LinearMap.finrank_le_finrank_of_injective (f := emb)
                    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : S.conjRep.fixed => x.1) h)))
                have hrange_le : Module.finrank (ZMod 2) (LinearMap.range τ) ≤ 1 := by
                  rw [← hz1]; exact Submodule.finrank_le _
                have hrn := LinearMap.finrank_range_add_finrank_ker τ
                omega
              have hER_ge1 : 1 ≤ Module.finrank (ZMod 2) ER := by
                rw [← hz1]; exact Submodule.finrank_mono hV_le_ER
              -- Also U ≤ R (since every element of Z(G) lies in R, or specifically u = r^(2^j / 2) ∈ R)!
              have hU_le_R : U ≤ R := fun z hz => by
                rcases hG_cov z with hzR | htzR
                · exact hzR
                · exfalso
                  rcases htzR with ⟨a, ha⟩
                  have ha' : r ^ a = t⁻¹ * z := ha
                  have hz_eq : z = t * r ^ a := by rw [ha']; group
                  have h1 : z⁻¹ * r * z = r := by rw [mul_assoc, Subgroup.mem_center_iff.mp (hU_cent hz) r]; group
                  have h2 : z⁻¹ * r * z = r ^ k := by
                    calc z⁻¹ * r * z = r ^ (-a) * (t⁻¹ * r * t) * r ^ a := by rw [hz_eq, zpow_neg]; group
                      _ = r ^ (-a) * r ^ k * r ^ a := by rw [ht_act]
                      _ = r ^ k := by
                          rw [← zpow_natCast, ← zpow_add, ← zpow_add]; simp only [neg_add_cancel_comm, zpow_natCast]
                  rw [h1] at h2
                  have h8 : 8 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
                  have hk_pos : 1 ≤ k := by rcases hkl_qsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
                  have hsub : r ^ (k - 1) = 1 := mul_left_cancel (a := r) (by
                    rw [← pow_succ', Nat.sub_add_cancel hk_pos, mul_one]; exact h2.symm)
                  have hdvd : 2 ^ j ∣ k - 1 := by have h0 := orderOf_dvd_of_pow_eq_one hsub; rw [hr_ord] at h0; exact h0
                  have hpos : 0 < k - 1 := by rcases hkl_qsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
                  have := Nat.le_of_dvd hpos hdvd
                  rcases hkl_qsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              by_cases hdim2 : Module.finrank (ZMod 2) ER = 2
              · exact S.lemma_support_dim2 hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU hN_Y hN_pow
                  R hR_cyc hR_idx hU_le_R hdim2
              · have hER_eq_V : ER = S.conjRep.fixed :=
                  (Submodule.eq_of_le_of_finrank_eq hV_le_ER (by omega)).symm
                exact S.prop_cyclic_section72 hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU hN_Y hN_pow
                  j k l hj3 r t hr_ord ht_notR hG_cov ht_act ht_sq hkl_qsd hER_eq_V
  · exact S.exists_noninner_of_not_saturated hsat

end Section7Part2

end BerkovichOuterOrder
