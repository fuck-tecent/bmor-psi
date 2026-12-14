import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Mass
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Regime
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Spectrum

/-!
# Packing the narrow arc into the ambient grid

The map (u,h) ↦ u+h is injective for u of order dividing
floor(X/(4Q)) and h on the central arc.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

structure Grid (X Q P : ℕ) : Prop where
  large : 10 * X ≤ P
  cover : Q.factorial ∣ P
  fine : ∀ L : ℕ, 0 < L → L ≤ X → L ∣ P

theorem grid_exists (X Q : ℕ) : ∃ P, Grid X Q P := by
  refine ⟨(10*X+Q).factorial,?_⟩
  exact ⟨(by exact (show 10*X ≤ 10*X+Q by omega).trans (Nat.self_le_factorial _)),
    Nat.factorial_dvd_factorial (by omega),fun L hl he => Nat.dvd_factorial hl (by omega)⟩

lemma Grid.pos (hg : Grid X Q P) (hx : 0 < X) : 0 < P := by have := hg.large;omega

lemma Regime.qsmall (hr : Regime f D X Y Q) : 8 * Q ≤ X := by
  have hh : 8 * Q ≤ Y := by exact_mod_cast hr.small
  exact hh.trans ((Nat.le_mul_of_pos_right _ hr.ypos).trans hr.yx)

lemma Regime.disjoint (hr : Regime f D X Y Q) : 2*(Q:ℝ)^3 < X := by
  have hq : Q ≤ Q*Q := Nat.le_mul_of_pos_right _ hr.qpos
  refine lt_of_le_of_lt ?_ (hr.sep.trans_le (Nat.cast_le.mpr hr.yx))
  gcongr

lemma pack {L : ℕ} (hx : 0 < X) (hp : 0 < P) (hl : 0 < L) (hd : L ∣ P)
    (he : L * (4*Q) ≤ X) :
    L^2 * #(band P Q X) ≤ P^2 := by
  let U := tors K L ×ˢ band P Q X
  let g : Fr K × Fr K → Fr K := fun p => p.1 + p.2
  have hi : Set.InjOn g U := by
    rintro ⟨r,h⟩ ha ⟨s,k⟩ hb hab
    obtain ⟨hr,hh⟩ := mem_product.mp ha
    obtain ⟨hs,hk⟩ := mem_product.mp hb
    change r+h = s+k at hab
    have hrs : r = s := by
      by_contra hn
      have hd' := order_mul_width (sub_ne_zero.mpr hn) hl ((mem_tors hl).mp (sub_mem_tors hr hs))
      have h₁ : width (r-s) ≤ 2*(Q:ℝ)/X := by
        rw [show r-s = k-h by rw [sub_eq_sub_iff_add_eq_add,add_comm k];exact hab,two_mul,add_div]
        exact (width_sub_le k h).trans (add_le_add (mem_filter.mp hk).2 (mem_filter.mp hh).2)
      have h₂ : 1 ≤ (L:ℝ)*(2*Q/X) := hd'.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h₂
      have h₃ : (L:ℝ)*(4*Q) ≤ X := by exact_mod_cast he
      linarith only [h₂,h₃,show (0:ℝ) < X by positivity]
    subst s
    exact Prod.ext rfl (add_left_cancel hab)
  have hs : U.image g ⊆ tors K P := by
    intro t ht
    obtain ⟨⟨u,h⟩,hh,rfl⟩ := mem_image.mp ht
    obtain ⟨hu,hh⟩ := mem_product.mp hh
    exact add_mem_tors (tors_mono hp hd hu) (mem_filter.mp hh).1
  have ht := card_le_card hs
  rwa [card_image_of_injOn hi,card_product,card_tors K hl,card_tors K hp,deg_eq,rankTwo] at ht

lemma band_card (hr : Regime f D X Y Q) (hg : Grid X Q P) :
    (#(band P Q X):ℝ) * (X:ℝ)^2 ≤ 64*(P:ℝ)^2*(Q:ℝ)^2 := by
  let L := X / (4*Q)
  have hq := hr.qpos
  have he := hr.qsmall
  have hl : 0 < L := Nat.div_pos (by omega) (by omega)
  have hp := pack hr.xpos (hg.pos hr.xpos) hl (hg.fine _ hl (Nat.div_le_self _ _))
    (Nat.div_mul_le_self X (4*Q))
  have hw : X ≤ 8*Q*L := by
    have h₁ := Nat.mod_add_div X (4*Q)
    have h₂ := Nat.mod_lt X (show 0 < 4*Q by omega)
    change X % (4*Q) + 4*Q*L = X at h₁
    rw [show 8*Q*L = 2*(4*Q*L) by ring]
    omega
  have h₁ : (X:ℝ) ≤ 8*Q*L := by exact_mod_cast hw
  have h₂ : (L:ℝ)^2 * #(band P Q X) ≤ (P:ℝ)^2 := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
    (by positivity : (0:ℝ) ≤ #(band P Q X))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 64*(Q:ℝ)^2)]

end SLEis
end
