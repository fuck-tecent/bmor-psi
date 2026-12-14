import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridDefs

/-! Counting complete boxes by their independent local coordinates. -/

noncomputable section
namespace PreGcd
open Finset
open scoped Classical

private theorem period_injective {k : ℕ} (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p) :
    Set.InjOn (fun x : Fin k → ℕ => fun p : D => fun i => (x i : ZMod p.val))
      ↑(grid (fun _ : Fin k => ∏ p ∈ D, p)) := by
  intro x hx y hy hxy
  funext i
  have hx' := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have hy' := mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  dsimp only at hx' hy'
  have he : ((∏ p ∈ D, p : ℕ):ℤ) ∣ (y i:ℤ) - x i := by
    rw [Nat.cast_prod]
    refine prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (hD p hp) (hD q hq)).mpr hpq).isCoprime
    · intro p hp
      exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp
        (congrFun (congrFun hxy ⟨p,hp⟩) i)).dvd
  have hz := Int.eq_zero_of_abs_lt_dvd he (by rw [abs_lt]; omega)
  omega

theorem grid_period {k : ℕ} (bad : (p : ℕ) → (Fin k → ZMod p) → Prop)
    (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p) :
    let q := ∏ p ∈ D, p
    (((grid (fun _ : Fin k => q)).filter fun x => ∀ p ∈ D, hit bad p x).card:ℝ) =
      (q:ℝ)^k * ∏ p ∈ D, badFrac bad p := by
  let q := ∏ p ∈ D, p
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hD p.val p.property).ne_zero⟩
  let A := grid (fun _ : Fin k => q)
  let enc (x : Fin k → ℕ) := fun p : D => fun i => (x i : ZMod p.val)
  let B := fun p : D => (univ : Finset (Fin k → ZMod p.val)).filter (bad p.val)
  have hi : Set.InjOn enc ↑A := period_injective D hD
  have hall : A.image enc = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn hi,card_univ,Fintype.card_pi]
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,A,grid,Fintype.card_piFinset,
      Nat.card_Icc,Nat.add_sub_cancel,prod_const,card_univ]
    rw [prod_pow]
    exact le_of_eq (congrArg (fun m : ℕ => m^k) (prod_attach D (fun p => p)))
  let S := A.filter fun x => ∀ p ∈ D, hit bad p x
  have himg : S.image enc = Fintype.piFinset B := by
    ext z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show z ∈ A.image enc by rw [hall]; exact mem_univ z)
    rw [Fintype.mem_piFinset]
    constructor
    · intro h p
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
      have hxy := hi hy₁ hx he
      subst y
      exact mem_filter.mpr ⟨mem_univ _,hy₂ p.val p.property⟩
    · intro h
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,fun p hp =>
        (mem_filter.mp (h ⟨p,hp⟩)).2⟩, rfl⟩
  have hs : Set.InjOn enc ↑S := hi.mono fun _ hx => (mem_filter.mp hx).1
  change (S.card:ℝ) = (q:ℝ)^k * ∏ p ∈ D, badFrac bad p
  rw [← card_image_of_injOn hs,himg,Fintype.card_piFinset,Nat.cast_prod]
  have hq : (q:ℝ)^k = ∏ p ∈ D, (p:ℝ)^k := by rw [prod_pow,← Nat.cast_prod]
  rw [hq,← prod_mul_distrib,← prod_attach D (fun p => (p:ℝ)^k * badFrac bad p)]
  refine prod_congr rfl fun p _ => ?_
  have hp := hD p.val p.property
  have hp' : (p.val:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [badFrac,dite_eq_left hp, mul_div_cancel₀ _ (pow_ne_zero _ hp')]

end PreGcd
