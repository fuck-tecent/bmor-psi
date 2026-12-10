import Mathlib

/-!
# Counting tuples with a nonzero determinant divisible by h

In Wang, Hexagon §5.2, fix g, the first side, the second frequency,
and the determinant. On such a fiber the product of the two remaining
coordinates is fixed and nonzero. Its positive divisors therefore
parametrize the fiber injectively.
-/

open Finset

namespace LichtmanDeterminant

private def rows (M h : ℕ) : Finset ℤ :=
  (Icc (-(M : ℤ)) M).filter (fun n => n ≠ 0 ∧ h ∣ n.natAbs)

private lemma rows_bound (M h : ℕ) (hh : 0 < h) :
    (rows M h).card ≤ M / h * 2 := by
  let s := (Icc 1 (M / h)).product (univ : Finset Bool)
  have hs : s.card = M / h * 2 := by
    simp [s, card_product, Nat.card_Icc]
  rw [← hs]
  refine card_le_card_of_injOn (fun n : ℤ => (n.natAbs / h, decide (0 < n))) ?_ ?_
  · intro n hn
    obtain ⟨hi,hn0,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_univ _⟩
    · exact Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hd) hh
    · exact Nat.div_le_div_right (by omega : n.natAbs ≤ M)
  · intro a ha b hb hab
    have da := (mem_filter.mp ha).2.2
    have db := (mem_filter.mp hb).2.2
    have eq := congrArg Prod.fst hab
    have sign := congrArg Prod.snd hab
    change a.natAbs / h = b.natAbs / h at eq
    have ab := (Nat.div_mul_cancel da).symm.trans
      ((congrArg (· * h) eq).trans (Nat.div_mul_cancel db))
    change decide (0 < a) = decide (0 < b) at sign
    simp only [decide_eq_decide] at sign
    omega

private lemma prod_bound {j : ℤ} {l U J : ℕ}
    (hj : j ∈ (Icc (-(J : ℤ)) J).erase 0) (hl : l ∈ Ioc U (2*U)) :
    (j * (l : ℤ)).natAbs ≤ 2*J*U := by
  have hi := mem_Icc.mp (mem_erase.mp hj).2
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul (show j.natAbs ≤ J by omega) (mem_Ioc.mp hl).2).trans_eq (by ring)

end LichtmanDeterminant

open LichtmanDeterminant

theorem Conjectures.Goldbach.AlpogeWangLichtmanDivisibleDeterminantCount : (by
  classical
  exact
    ∀ (G U J h T : ℕ), 0 < G → 0 < U → 0 < h →
      (∀ m ∈ Finset.Icc 1 (4*J*U), m.divisors.card ≤ T) →
      let gShell := Finset.Ico G (2*G)
      let side := Finset.Ioc U (2*U)
      let freq := (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0
      let tuples := (gShell.product ((side.product side).product (freq.product freq))).filter
        (fun a =>
          let n := a.2.2.2 * (a.2.1.1 : ℤ) - a.2.2.1 * (a.2.1.2 : ℤ)
          n ≠ 0 ∧ h ∣ n.natAbs)
      (tuples.card : ℝ) ≤ 16 * (G : ℝ) * (J : ℝ)^2 * (U : ℝ)^2 * (T : ℝ) / (h : ℝ)) := by

  classical
  intro G U J h T _ _ hh hT gShell side freq tuples
  let key (a : ℕ × ((ℕ × ℕ) × (ℤ × ℤ))) :=
    (a.1, a.2.1.1, a.2.2.2, a.2.2.2 * (a.2.1.1 : ℤ) - a.2.2.1 * (a.2.1.2 : ℤ))
  let target := gShell.product (side.product (freq.product (rows (4*J*U) h)))
  have ht : ∀ a ∈ tuples, key a ∈ target := by
    rintro ⟨g,⟨l,r⟩,j,k⟩ ha
    simp only [tuples, mem_filter, product_eq_sprod, mem_product] at ha
    obtain ⟨⟨hg, ⟨hl,hr⟩, hj,hk⟩, hn, hd⟩ := ha
    refine mem_product.mpr ⟨hg, mem_product.mpr ⟨hl, mem_product.mpr ⟨hk, ?_⟩⟩⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_, hn, hd⟩
    have hb : (k * (l : ℤ) - j * (r : ℤ)).natAbs ≤ 4*J*U :=
      (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (prod_bound hk hl)
        (prod_bound hj hr)).trans_eq (by ring))
    change -((4*J*U : ℕ) : ℤ) ≤ k * (l : ℤ) - j * (r : ℤ) ∧
      k * (l : ℤ) - j * (r : ℤ) ≤ ((4*J*U : ℕ) : ℤ)
    omega
  have fiber : ∀ b ∈ target, (tuples.filter (fun a => key a = b)).card ≤ T := by
    rintro ⟨g,l,k,n⟩ _
    let F := tuples.filter (fun a => key a = (g,l,k,n))
    change F.card ≤ T
    rcases F.eq_empty_or_nonempty with he | ⟨⟨g',⟨l',r⟩,j,k'⟩,ha⟩
    · simp [he]
    simp only [F, mem_filter, key, Prod.mk.injEq] at ha
    obtain ⟨ha, rfl, rfl, rfl, rfl⟩ := ha
    simp only [tuples, mem_filter, product_eq_sprod, mem_product] at ha
    obtain ⟨⟨_, ⟨_,hr⟩, hj,_⟩,_⟩ := ha
    have hj0 := (mem_erase.mp hj).1
    have hr0 : (r : ℤ) ≠ 0 := by have := (mem_Ioc.mp hr).1; omega
    have hp : (j * (r : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hj0 hr0)
    have hb := (prod_bound hj hr).trans
      (Nat.mul_le_mul_right U (Nat.mul_le_mul_right J (by decide : 2 ≤ 4)))
    refine le_trans ?_ (hT (j * (r : ℤ)).natAbs (mem_Icc.mpr (by omega)))
    refine card_le_card_of_injOn (fun a => a.2.1.2) ?_ ?_
    · rintro ⟨g₁,⟨l₁,s⟩,i,k₁⟩ hs
      change _ ∈ F at hs
      simp only [F, mem_filter, key, Prod.mk.injEq] at hs
      obtain ⟨_, rfl, rfl, rfl, he⟩ := hs
      have eq : i * (s : ℤ) = j * (r : ℤ) := by omega
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hp⟩
      rw [← eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    · rintro ⟨g₁,⟨l₁,s⟩,i,k₁⟩ hs ⟨g₂,⟨l₂,t⟩,i',k₂⟩ ht' hst
      change _ ∈ F at hs ht'
      simp only [F, mem_filter, key, Prod.mk.injEq] at hs ht'
      obtain ⟨hs, rfl, rfl, rfl, he⟩ := hs
      obtain ⟨_, rfl, rfl, rfl, he'⟩ := ht'
      change s = t at hst
      subst t
      simp only [tuples, mem_filter, product_eq_sprod, mem_product] at hs
      have s0 : (s : ℤ) ≠ 0 := by have := (mem_Ioc.mp hs.1.2.1.2).1; omega
      have e : i = i' := mul_right_cancel₀ s0 (by omega)
      subst i'
      rfl
  have hcard := card_le_mul_card_image_of_maps_to ht T fiber
  have cf : freq.card = 2 * J := by
    unfold freq
    rw [card_erase_of_mem (mem_Icc.mpr (by omega)), Int.card_Icc]
    omega
  have cg : gShell.card = G := by unfold gShell; rw [Nat.card_Ico]; omega
  have cs : side.card = U := by unfold side; rw [Nat.card_Ioc]; omega
  simp only [target, product_eq_sprod, card_product, cf, cs, cg] at hcard
  have b := hcard.trans (Nat.mul_le_mul_left T (Nat.mul_le_mul_left G
    (Nat.mul_le_mul_left U (Nat.mul_le_mul_left (2*J) (rows_bound (4*J*U) h hh)))))
  have final : tuples.card * h ≤ 16 * G * J^2 * U^2 * T := by
    calc
      _ ≤ T * (G * (U * (2 * J * (4*J*U/h*2)))) * h := Nat.mul_le_mul_right _ b
      _ = T * (G * (U * (2 * J * ((4*J*U/h*h)*2)))) := by ring
      _ ≤ T * (G * (U * (2 * J * ((4*J*U)*2)))) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)))))
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity : (0:ℝ) < h)).mpr
  exact_mod_cast final
