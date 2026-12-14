import Mathlib
open Finset
set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Ge05BoxCrt : (by
  classical
  exact
    let box := fun (d R : ℕ) (b : Fin d → ℤ) =>
      Fintype.piFinset (fun i => Finset.Ico (b i) (b i + R))
    let hit := fun (d : ℕ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)) (p : ℕ) (x : Fin d → ℤ) =>
      (fun i => (x i : ZMod p)) ∈ E p
    let μ := fun (d : ℕ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)) (p : ℕ) =>
      ((E p).card : ℝ) / (p : ℝ)^d
    ∀ d : ℕ, 1 ≤ d → ∀ (S : Finset ℕ) (R : ℕ) (b : Fin d → ℤ)
      (E : ∀ p : ℕ, Finset (Fin d → ZMod p)), (∀ p ∈ S, p.Prime) →
      let M := ∏ p ∈ S, p
      M ≤ R →
      |(((box d R b).filter (fun x => ∀ p ∈ S, hit d E p x)).card : ℝ) -
        (R : ℝ)^d * ∏ p ∈ S, μ d E p| ≤
        (2 : ℝ)^d * M * (R : ℝ)^(d-1)) := by
  classical
  intro box hit μ d hd S R b E hp M hR
  have hm : 0 < M := prod_pos fun p h => (hp p h).pos
  have hm' : (0 : ℤ) < M := by exact_mod_cast hm
  let q := R / M
  let L := q * M
  have hl : L ≤ R := Nat.div_mul_le_self R M
  let B := fun (r : ℕ) => Fintype.piFinset (fun i => Ico (b i) (b i + r))
  have cb (r : ℕ) : (B r).card = r ^ d := by
    simp [B, Fintype.card_piFinset, Int.card_Ico]
  let P := fun x : Fin d → ℤ => ∀ p ∈ S, (fun i => (x i : ZMod p)) ∈ E p
  let nz : ∀ p : S, NeZero (p : ℕ) := fun p => ⟨(hp p p.property).ne_zero⟩
  let A := Fintype.piFinset (fun _ : Fin d => Ico (0 : ℤ) (q : ℤ))
  let T := Fintype.piFinset (fun p : S => E p)
  let F := fun x : Fin d → ℤ =>
    ((fun i => (x i - b i) / (M : ℤ)), (fun (p : S) (i : Fin d) => (x i : ZMod (p : ℕ))))
  have inj : Set.InjOn F ↑(B L) := by
    intro x _ y _ h
    funext i
    have he : (x i - b i) / (M : ℤ) = (y i - b i) / (M : ℤ) :=
      congrFun (congrArg Prod.fst h) i
    have dv : (M : ℤ) ∣ y i - x i := by
      dsimp [M]
      rw [Nat.cast_prod]
      apply prod_dvd_of_coprime
      · intro p h₁ r h₂ hn
        exact Int.isCoprime_iff_nat_coprime.mpr (by
          simpa using (Nat.coprime_primes (hp p h₁) (hp r h₂)).mpr hn)
      · intro p h₁
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
          (congrFun (congrFun (congrArg Prod.snd h) ⟨p,h₁⟩) i)
    have em : Int.ModEq (M : ℤ) (x i - b i) (y i - b i) := by
      rw [Int.modEq_iff_dvd, sub_sub_sub_cancel_right]
      exact dv
    have e := Int.emod_add_mul_ediv (x i - b i) M
    rw [he, show (x i - b i) % (M : ℤ) = (y i - b i) % (M : ℤ) from em,
      Int.emod_add_mul_ediv] at e
    omega
  have ca : A.card = q ^ d := by simp [A, Fintype.card_piFinset, Int.card_Ico]
  let U := Fintype.piFinset (fun p : S => (univ : Finset (Fin d → ZMod (p : ℕ))))
  have cu : U.card = M ^ d := by
    simp only [U, Fintype.card_piFinset, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    rw [prod_pow, prod_coe_sort S (fun p => p)]
  have full : (B L).image F = A ×ˢ U := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, Fintype.mem_piFinset.mpr fun _ => mem_univ _⟩
      intro i
      obtain ⟨ha,hb⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
      dsimp [L] at hb
      exact mem_Ico.mpr ⟨Int.ediv_nonneg (sub_nonneg.mpr ha) hm'.le,
        (Int.ediv_lt_iff_lt_mul hm').mpr (by omega)⟩
    · rw [card_product, ca, cu, card_image_of_injOn inj, cb, show L = q * M from rfl, mul_pow]
  have cnt : ((B L).filter P).card = q ^ d * T.card := by
    have inj2 : Set.InjOn F ↑((B L).filter P) := inj.mono (by intro x hx; exact (mem_filter.mp hx).1)
    rw [← card_image_of_injOn inj2, ← ca, ← card_product]
    congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨(mem_product.mp (full ▸ mem_image_of_mem F ha : F x ∈ A ×ˢ U)).1,
        Fintype.mem_piFinset.mpr fun p => hb p p.property⟩
    · intro hz
      have hu : z ∈ A ×ˢ U := mem_product.mpr ⟨(mem_product.mp hz).1,
        Fintype.mem_piFinset.mpr fun _ => mem_univ _⟩
      rw [← full] at hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem F (mem_filter.mpr ⟨hx, fun p h =>
        Fintype.mem_piFinset.mp (mem_product.mp hz).2 ⟨p,h⟩⟩)
  have ct : T.card = ∏ p ∈ S, (E p).card := by
    unfold T
    rw [Fintype.card_piFinset, prod_coe_sort S (fun p => (E p).card)]
  let D := (T.card : ℝ) / (M : ℝ)^d
  have hD : (∏ p ∈ S, μ d E p) = D := by
    dsimp only [μ,D,M]
    rw [prod_div_distrib, prod_pow, ct, Nat.cast_prod, Nat.cast_prod]
  have d0 : 0 ≤ D := by unfold D; positivity
  have d1 : D ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    have ht : T ⊆ U := fun x _ => Fintype.mem_piFinset.mpr fun _ => mem_univ _
    exact_mod_cast (card_le_card ht).trans_eq cu
  have hcnt : (((B L).filter P).card : ℝ) = (L : ℝ)^d * D := by
    rw [cnt]
    dsimp only [L,D]
    push_cast
    rw [mul_pow]
    have hmr : (M : ℝ) ≠ 0 := by positivity
    field_simp
  have sub : B L ⊆ B R := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨ha,hb⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    exact mem_Ico.mpr ⟨ha, by omega⟩
  have lo : (((B L).filter P).card : ℝ) ≤ ((B R).filter P).card := by
    exact_mod_cast card_le_card (filter_subset_filter P sub)
  have hi : (((B R).filter P).card : ℝ) + (L : ℝ)^d ≤
      (((B L).filter P).card : ℝ) + (R : ℝ)^d := by
    have hn := card_le_card (filter_subset_filter (fun x => ¬ P x) sub)
    have a := card_filter_add_card_filter_not (s := B L) P
    have c := card_filter_add_card_filter_not (s := B R) P
    rw [cb] at a c
    exact_mod_cast (show ((B R).filter P).card + L ^ d ≤ ((B L).filter P).card + R ^ d by omega)
  have lr : (L : ℝ) ≤ R := by exact_mod_cast hl
  have v : 0 ≤ (R : ℝ)^d - (L : ℝ)^d := sub_nonneg.mpr (by gcongr)
  change |(((B R).filter P).card : ℝ) - (R : ℝ)^d * ∏ p ∈ S, μ d E p| ≤ _
  rw [hD]
  apply le_trans (b := (R : ℝ)^d - (L : ℝ)^d)
  · rw [abs_le]
    constructor
    · linarith only [lo,hcnt,mul_le_mul_of_nonneg_left d1 v]
    · linarith only [hi,hcnt,mul_nonneg v d0]
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le (R : ℝ) (L : ℝ) d).trans ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr lr), abs_of_nonneg (Nat.cast_nonneg R),
    abs_of_nonneg (Nat.cast_nonneg L), max_eq_left lr, mul_comm ((2 :  ℝ)^d)]
  have rem : (R : ℝ) - L ≤ M := by
    rw [sub_le_iff_le_add]
    have hr := Nat.mod_add_div R M
    rw [mul_comm M] at hr
    exact_mod_cast (show R ≤ M + L by have := Nat.mod_lt R hm; unfold L q; omega)
  have dim : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (@Nat.lt_two_pow_self d).le
  gcongr
