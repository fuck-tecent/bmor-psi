import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentProducts
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentVariance

/- Local estimates for fixed h,g. All six families have the same cost,
   including when t runs in a short interval next to an endpoint. -/
namespace GBDiag.MF

open Finset GreenTao
open scoped BigOperators

variable {w₀ w c Z M N₁ N₂ H : ℕ}
    (ctx : Context w₀ w c Z M N₁ N₂ H)
    (a b : ℕ) (h g : ℤ)

include ctx

private theorem seg_ne : (seg H).Nonempty := by
  refine ⟨1, mem_Icc.mpr ⟨le_rfl, ?_⟩⟩
  exact_mod_cast (ctx.Mpos.trans ctx.lH)

private theorem seg_long : M ≤ (seg H).card := by
  simpa [seg, Int.card_Icc] using ctx.lH

theorem first_le :
    zAv N₁ N₂ H c (fun _ _ _ x => majorX (gtW w) Z b x) ≤ 2 + cost w₀ Z M h g := by
  have H₁ := rows_bound ctx 0 b h g 0 (seg H) ⟨1,H,rfl⟩ (seg_long ctx)
    first first_inj (by decide)
  simp only [first_mask, pow_one, first_prod, expect_const (seg_ne ctx)] at H₁
  exact sub_le_iff_le_add'.mp (abs_le.mp H₁).2

theorem second_le :
    zAv N₁ N₂ H c (fun i _ _ x => momA₂ (majorX (gtW w) Z b) (gtW w₀) h g i x) ≤
      2^2 + cost w₀ Z M h g := by
  have H₂ := rows_bound ctx 0 b h g g (seg H) ⟨1,H,rfl⟩ (seg_long ctx)
    second second_inj (by decide)
  simp only [second_mask, second_prod, expect_const (seg_ne ctx)] at H₂
  exact sub_le_iff_le_add'.mp (abs_le.mp H₂).2

theorem third_le :
    zAv N₁ N₂ H c (fun i j _ x => momA₃ (majorX (gtW w) Z b) (gtW w₀) h g i j x) ≤
      2^4 + cost w₀ Z M h g := by
  have H₃ := rows_bound ctx 0 b h g (h+g) (seg H) ⟨1,H,rfl⟩ (seg_long ctx)
    third third_inj (by decide)
  simp only [third_mask, third_prod, expect_const (seg_ne ctx)] at H₃
  exact sub_le_iff_le_add'.mp (abs_le.mp H₃).2

theorem u_est :
    |zAv N₁ N₂ H c (momU (majorX (gtW w) Z b) (gtW w₀) h g) - 2^8| ≤
      cost w₀ Z M h g := by
  simpa only [urow_mask, urow_prod, expect_const (seg_ne ctx)] using
    rows_bound ctx 0 b h g 0 (seg H) ⟨1,H,rfl⟩ (seg_long ctx) urow urow_inj (by decide)

theorem ug_est (S : Finset ℤ) (hS : ∃ l u : ℤ, S = Icc l u) (hM : M ≤ S.card) :
    |zAv N₁ N₂ H c (fun i j k x =>
      momU (majorX (gtW w) Z b) (gtW w₀) h g i j k x *
      (𝔼 t ∈ S, momG (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) (gtW w₀) a
        h g i j k x t)) - 2^20| ≤ cost w₀ Z M h g := by
  have hne := Finset.card_pos.mp (ctx.Mpos.trans hM)
  simpa only [ug_mask, ug_prod, expect_const hne, ← mul_expect] using
    rows_bound ctx a b h g 0 S hS hM ug ug_inj (by decide)

theorem ugg_est (S : Finset ℤ) (hS : ∃ l u : ℤ, S = Icc l u) (hM : M ≤ S.card) :
    |zAv N₁ N₂ H c (fun i j k x => 𝔼 t ∈ S, 𝔼 t' ∈ S,
      momU (majorX (gtW w) Z b) (gtW w₀) h g i j k x *
        momG (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) (gtW w₀) a h g i j k x t *
        momG (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) (gtW w₀) a h g i j k x t') -
          2^32| ≤ cost w₀ Z M h g := by
  let : DecidableEq GIndex := inferInstance
  simpa only [ugg_mask, ugg_prod] using
    rows_bound ctx a b h g 0 S hS hM ugg ugg_inj (by decide)

theorem edge_le (T : ℕ) (S : Finset ℤ) (hs : S = stripL T N₂ ∨ S = stripR T N₂) :
    zAv N₁ N₂ H c (fun i j k x =>
      momU (majorX (gtW w) Z b) (gtW w₀) h g i j k x *
      (𝔼 t ∈ S, momG (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) (gtW w₀) a
        h g i j k x t)) ≤ 2^20 + cost w₀ Z M h g := by
  have hS : ∃ l u : ℤ, S = Icc l u := by
    rcases hs with rfl | rfl <;> exact ⟨_,_,rfl⟩
  have hM : M ≤ S.card := by
    apply ctx.l₂.trans
    rcases hs with rfl | rfl <;> simp only [stripL, stripR, Int.card_Icc] <;> omega
  exact sub_le_iff_le_add'.mp (abs_le.mp (ug_est ctx a b h g S hS hM)).2

theorem var_le (T : ℕ) (hT : M ≤ T) :
    zAv N₁ N₂ H c (fun i j k x =>
      momU (majorX (gtW w) Z b) (gtW w₀) h g i j k x *
      ((𝔼 t ∈ boxT T, momG (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) (gtW w₀) a
        h g i j k x t) - 2^12)^2) ≤ 2^26 * cost w₀ Z M h g := by
  have hs : ∃ l u : ℤ, boxT T = Icc l u := ⟨_,_,rfl⟩
  have hM : M ≤ (boxT T).card := by rw [boxT, Int.card_Icc]; omega
  exact zAv_variance N₁ N₂ H c (boxT T)
    (momU (majorX (gtW w) Z b) (gtW w₀) h g)
    (momG (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) (gtW w₀) a h g)
    (cost w₀ Z M h g) (u_est ctx b h g) (ug_est ctx a b h g _ hs hM)
    (ugg_est ctx a b h g _ hs hM)

end GBDiag.MF
