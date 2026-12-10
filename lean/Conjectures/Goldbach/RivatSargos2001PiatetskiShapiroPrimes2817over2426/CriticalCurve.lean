import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthSampling
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TangentCover

/-! Ordered collisions of the quadratic and quartic coefficient samples. -/

namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

/-- The quadratic coordinate is periodic and the quartic coordinate is taken
in its actual real window. -/
def derivativeCell (D₂ D₄ : ℝ → ℝ) (δ ρ : ℝ) (n : ℤ) : ℤ × ℤ :=
  (⌊Int.fract (D₂ n) / δ⌋, ⌊D₄ n / (12*ρ)⌋)

theorem quadratic_cell_gap {x y δ : ℝ} (hδ : 0 < δ)
    (hf : ⌊Int.fract x / δ⌋ = ⌊Int.fract y / δ⌋) :
    ∃ z : ℤ, |y-x-z| < δ := by
  refine ⟨⌊y⌋-⌊x⌋,?_⟩
  have h1 := Int.floor_le (Int.fract x / δ)
  have h2 := Int.lt_floor_add_one (Int.fract x / δ)
  have h3 := Int.floor_le (Int.fract y / δ)
  have h4 := Int.lt_floor_add_one (Int.fract y / δ)
  rw [← hf] at h3 h4
  have hup : (Int.fract y-Int.fract x)/δ < 1 := by rw [sub_div]; linarith only [h1,h4]
  have hlo : (Int.fract x-Int.fract y)/δ < 1 := by rw [sub_div]; linarith only [h3,h2]
  push_cast
  rw [abs_lt]
  constructor <;> linarith only [(div_lt_iff₀ hδ).mp hup,(div_lt_iff₀ hδ).mp hlo,
    Int.floor_add_fract x,Int.floor_add_fract y]

/-- Split each ordered pair into its diagonal or an oriented positive difference. -/
theorem pair_gap_count {β : Type*} [DecidableEq β] (S G : Finset ℤ)
    (cell : ℤ → β) (T : ℤ → Finset ℤ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → cell x = cell y → y-x ∈ G ∧ x ∈ T (y-x)) :
    ((S ×ˢ S).filter (fun p => cell p.1 = cell p.2)).card ≤ S.card + 2*∑ d ∈ G,(T d).card := by
  classical
  let F := S.disjSum ((G.sigma T).disjSum (G.sigma T))
  let code := fun p : ℤ × ℤ =>
    if p.1 = p.2 then (Sum.inl p.1 : ℤ ⊕ (((_:ℤ) × ℤ) ⊕ ((_:ℤ) × ℤ))) else
    if p.1 < p.2 then Sum.inr (Sum.inl ⟨p.2-p.1,p.1⟩) else Sum.inr (Sum.inr ⟨p.1-p.2,p.2⟩)
  let decode : (ℤ ⊕ (((_:ℤ) × ℤ) ⊕ ((_:ℤ) × ℤ))) → ℤ × ℤ := fun v =>
    match v with
    | .inl x => (x,x)
    | .inr (.inl ⟨d,x⟩) => (x,x+d)
    | .inr (.inr ⟨d,x⟩) => (x+d,x)
  have inv (p : ℤ × ℤ) : decode (code p) = p := by
    obtain ⟨x,y⟩ := p
    dsimp only [code]
    split_ifs with hxy hlt
    · subst y; rfl
    · simp [decode]
    · simp [decode]
  have hin := Finset.card_le_card_of_injOn (s := (S ×ˢ S).filter (fun p => cell p.1 = cell p.2))
    (t := F) code (by
      intro p hp
      obtain ⟨x,y⟩ := p
      obtain ⟨hS,he⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hS
      dsimp only at he
      dsimp only [code]
      split_ifs with hxy hxy'
      · exact Finset.inl_mem_disjSum.mpr hx
      · exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
          (Finset.mem_sigma.mpr (h x hx y hy hxy' he)))
      · exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_sigma.mpr (h y hy x hx (by omega) he.symm))))
    (fun p _ q _ he => (inv p).symm.trans ((congrArg decode he).trans (inv q)))
  simpa only [F,card_disjSum,card_sigma,two_mul] using hin

/-- Bound all actual derivative-cell collisions by counts of integers near
the horizontal differences of the sampled quadratic coefficient. -/
theorem derivative_cell_collision_bound (S : Finset ℤ) (D₂ D₄ : ℝ → ℝ)
    {δ ρ lam : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hl : 0 < lam)
    (hg : ∀ t : ℝ, ∃ u, HasDerivAt D₄ u t ∧ lam ≤ u) (J : ℕ)
    (hJ : 12*ρ/lam < (J:ℝ)) :
    let box := derivativeCell D₂ D₄ δ ρ
    let T := fun d : ℤ => S.filter (fun x : ℤ => ∃ z : ℤ, |D₂ ((x:ℝ)+d)-D₂ x-z| < δ)
    ((S ×ˢ S).filter (fun p => box p.1 = box p.2)).card ≤
      S.card + 2*∑ d ∈ Ico (1:ℤ) J, (T d).card := by
  dsimp only
  apply pair_gap_count
  intro x hx y _ hxy hb
  have hxyR : (x:ℝ) < y := by exact_mod_cast hxy
  have h1 := congrArg Prod.fst hb
  have h2 := congrArg Prod.snd hb
  dsimp only [derivativeCell] at h1 h2
  have hh := quartic_box_separation hxyR hl hρ (fun t _ => hg t) h2
  have hd : y-x < (J:ℤ) := by exact_mod_cast hh.trans_lt hJ
  refine ⟨mem_Ico.mpr ⟨by omega,hd⟩,mem_filter.mpr ⟨hx,?_⟩⟩
  push_cast
  rw [add_sub_cancel]
  exact quadratic_cell_gap hδ h1

/-- At the critical sizes, a sharp integer-near-curve estimate for each genuinely
shifted quadratic derivative implies that the ordered samples have O(k^7) collisions.
The chosen quartic width keeps all positive differences strictly below k^4. -/
theorem critical_derivative_collisions (S : Finset ℤ) (D₂ D₄ : ℝ → ℝ) (k : ℕ)
    (hk : 1 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ t : ℝ, ∃ u, HasDerivAt D₄ u t ∧ 1/(k:ℝ)^16 ≤ u)
    (hne : ∀ d ∈ Ico (1:ℤ) (k^4:ℕ),
      ((S.filter (fun x : ℤ => ∃ z : ℤ, |D₂ ((x:ℝ)+d)-D₂ x-z| < 1/(k:ℝ)^6)).card:ℝ) ≤
      C*((k:ℝ)^7*((d:ℝ)*(1/(k:ℝ)^16))^(1/3:ℝ)+(k:ℝ)^7*(1/(k:ℝ)^6)+
        Real.sqrt ((1/(k:ℝ)^6)/((d:ℝ)*(1/(k:ℝ)^16)))+1)) :
    let cell := derivativeCell D₂ D₄ (1/(k:ℝ)^6) (1/(24*(k:ℝ)^12))
    (((S ×ˢ S).filter (fun p => cell p.1 = cell p.2)).card:ℝ) ≤ (S.card:ℝ)+10*C*(k:ℝ)^7 := by
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hj : 12*(1/(24*(k:ℝ)^12))/(1/(k:ℝ)^16) < ((k^4:ℕ):ℝ) := by
    push_cast
    rw [show 12*(1/(24*(k:ℝ)^12))/(1/(k:ℝ)^16) = (k:ℝ)^4/2 by field_simp; ring]
    linarith only [show 0 < (k:ℝ)^4 by positivity]
  have h := derivative_cell_collision_bound S D₂ D₄ (δ := 1/(k:ℝ)^6) (by positivity)
    (by positivity) (by positivity) hg (k^4) hj
  dsimp only at h ⊢
  have hreal := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hreal
  have hs := critical_strip_sum k hk hC _ hne
  rw [Nat.cast_pow] at hs
  linarith only [hreal,hs]

end
end RivatSargos2001

/-! Critical integer-near-curve count for the Sargos fifth derivative test. -/
namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

/-- The geometric conditions for counting rational tangents at the critical
lengths. Here T grows dyadically, and s is the square root of the separation. -/
private theorem critical_geometry {T s A : ℝ} (hT : 1 ≤ T) (hs : 1 ≤ s) (hsT : s ≤ T^2)
    (hA : 1 ≤ A) :
    let δ := 1/T^6
    let μ := s^2/T^16
    let U := A*μ
    let W := T^4
    let B := T^5/s
    let Z := U*T^7+2*U*W+2*δ
    μ*B^2 = δ ∧ W*μ*(2*U*W/μ)^2 ≤ 4*A^2 ∧ δ*(2*U*W/μ) ≤ 4*A^2 ∧
    W*δ ≤ 4*A^2 ∧ δ*B ≤ 1 ∧ 2*U*W+2*δ ≤ (μ*B)*((2*A+2)*T^5) ∧
    Z*W^2 ≤ 5*A*T^3 ∧ Z*W*B ≤ 5*A*(T^3+B) := by
  dsimp only
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h2 : s^2 ≤ T^4 := (pow_le_pow_left₀ hs0.le hsT 2).trans_eq (by ring)
  have hp (i j : ℕ) (h : i ≤ j) := pow_le_pow_right₀ hT h
  have hOne (n : ℕ) : (1:ℝ) ≤ T^n := one_le_pow₀ hT
  have hAA : A ≤ A^2 := by simpa [sq] using (le_mul_of_one_le_right hA0.le hA)
  have hU : 2*(A*(s^2/T^16))*T^4/(s^2/T^16)=2*A*T^4 := by field_simp
  rw [hU]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
  · rw [show T^4*(s^2/T^16)*(2*A*T^4)^2 = (4*A^2)*(s^2/T^4) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h2)
  · rw [show 1/T^6*(2*A*T^4)=2*A/T^2 by field_simp]
    have h := div_le_self (show 0 ≤ 2*A by positivity) (hOne 2)
    linarith only [h,hAA,hA]
  · rw [show T^4*(1/T^6)=1/T^2 by field_simp]
    have h := div_le_self zero_le_one (hOne 2)
    linarith only [h,hAA,hA]
  · rw [show 1/T^6*(T^5/s)=1/(T*s) by field_simp]
    exact (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hT hs)
  · have hle : s^2/T^6 ≤ 1 := (div_le_one (by positivity)).mpr (h2.trans (hp 4 6 (by decide)))
    have hnorm : (2*(A*(s^2/T^16))*T^4+2*(1/T^6))*T^6 =
        2*A*(s^2/T^6)+2 := by field_simp
    have hnorm' : (s^2/T^16*(T^5/s)*((2*A+2)*T^5))*T^6 = (2*A+2)*s := by field_simp
    apply le_of_mul_le_mul_right (a := T^6) _ (by positivity)
    rw [hnorm,hnorm']
    nlinarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*A by positivity),
      le_mul_of_one_le_right (show 0 ≤ 2*A+2 by positivity) hs]
  · rw [show (A*(s^2/T^16)*T^7+2*(A*(s^2/T^16))*T^4+2*(1/T^6))*(T^4)^2 =
      A*(s^2/T)+2*A*(s^2/T^4)+2*T^2 by field_simp]
    have hx : s^2/T ≤ T^3 := (div_le_iff₀ hT0).mpr (h2.trans_eq (by ring))
    have hy := (div_le_one (by positivity : 0 < T^4)).mpr h2
    have hA3 := le_mul_of_one_le_right hA0.le (hOne 3)
    have ht3 := le_mul_of_one_le_left (show 0 ≤ T^3 by positivity) hA
    linarith only [mul_le_mul_of_nonneg_left hx hA0.le,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*A by positivity),hA3,ht3,hp 2 3 (by decide)]
  · rw [show (A*(s^2/T^16)*T^7+2*(A*(s^2/T^16))*T^4+2*(1/T^6))*T^4*(T^5/s) =
      A*s+2*A*(s/T^3)+2*((T^5/s)/T^2) by field_simp]
    have hs3 := hsT.trans (hp 2 3 (by decide))
    have hv := div_le_self hs0.le (hOne 3)
    have hv' := div_le_self (show 0 ≤ T^5/s by positivity) (hOne 2)
    have hAB := le_mul_of_one_le_left (show 0 ≤ T^5/s by positivity) hA
    linarith only [mul_le_mul_of_nonneg_left hs3 hA0.le,
      mul_le_mul_of_nonneg_left (hv.trans hs3) (show 0 ≤ 2*A by positivity),
      hv',hAB,mul_nonneg hA0.le (by positivity : 0 ≤ T^3),mul_nonneg hA0.le (by positivity : 0 ≤ T^5/s)]

/-- At fifth derivative scale T⁻¹⁶, a difference h with s²=h has curvature
comparable to s²/T¹⁶. This estimate is uniform in the lower derivatives. -/
theorem critical_curve_count (k j₀ : ℕ) {s A : ℝ} (hA : 1 ≤ A) (hA' : 2*A+2 ≤ (2:ℝ)^j₀)
    (hs : 1 ≤ s) (hsT : s ≤ ((2:ℝ)^k)^2)
    (S : Finset ℤ) (nearest : ℤ → ℤ) (F D E : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt F (D x) x) (hd : ∀ x, HasDerivAt D (E x) x)
    (hE : ∀ x, E x ∈ Set.Icc (s^2/((2:ℝ)^k)^16) (A*(s^2/((2:ℝ)^k)^16)))
    (hclose : ∀ x ∈ S, |F x-nearest x| ≤ 1/((2:ℝ)^k)^6)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ ((2:ℝ)^k)^7) :
    let T := (2:ℝ)^k
    let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
    (S.card:ℝ) ≤ 100*G*A*(T^3+T^5/s) := by
  let T := (2:ℝ)^k
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let μ := s^2/T^16
  let U := A*μ
  let B := T^5/s
  let Z := U*T^7+2*U*T^4+2*(1/T^6)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨hb,h1,h2,h3,h4,h5,h6,h7⟩ := critical_geometry hT hs hsT hA
  let J := j₀+5*k
  let K := 4*k
  let G := ((K:ℝ)+1)*(1+2*((J:ℝ)+1))*(400*A^2)
  have hG : 1 ≤ G := by
    dsimp [G]
    have h := one_le_pow₀ hA (n := 2)
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le <;> linarith only [Nat.cast_nonneg (α := ℝ) J,
        Nat.cast_nonneg (α := ℝ) K]
    · linarith only [h]
  change (S.card:ℝ) ≤ 100*G*A*(T^3+B)
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀,h₀⟩
  · simp only [card_empty,Nat.cast_zero]; positivity [hG]
  have hR (x : ℤ) (hx : x ∈ S) : |D x-D x₀| ≤ U*T^7 := by
    have hupper (t : ℝ) : |E t| ≤ U := by rw [abs_of_nonneg (hμ.le.trans (hE t).1)]; exact (hE t).2
    have hL := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (_ : t ∈ Set.univ) => (hd t).hasDerivWithinAt)
      (fun t _ => (show ‖E t‖ ≤ U from hupper t)) convex_univ
      (Set.mem_univ (x₀:ℝ)) (Set.mem_univ (x:ℝ))
    exact hL.trans (mul_le_mul_of_nonneg_left (hdiam x hx x₀ h₀) hU)
  have hJK : (2:ℝ)^J = 2^j₀*T^5 := by simp [J,T,pow_add,show 5*k=k*5 by omega,pow_mul]
  have hK : (2:ℝ)^K = T^4 := by simp [K,T,show 4*k=k*4 by omega,pow_mul]
  have hh := curvature_strip_count S nearest F D E
    (δ := 1/T^6) (μ := μ) (U := U) (W := T^4) (M := T^7) (B := B)
    (A := 4*A^2) (R := U*T^7) (by positivity) hμ hU (by positivity) (by positivity)
    hB (by nlinarith only [one_le_pow₀ hA (n := 2)]) (by positivity) hb h1 h2 h3 h4
    hf hd hE hclose hdiam hR J K (by
      rw [hJK]
      exact h5.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA' (by positivity))
        (mul_nonneg hμ.le hB.le))) hK.ge
  rw [hK] at hh
  have hid : 2*T^7/T^4 = 2*T^3 := by field_simp
  rw [hid] at hh
  have heq : ((K:ℝ)+1)*((1+2*((J:ℝ)+1))*(100*(4*A^2))) = G := by dsimp [G]; ring
  rw [heq] at hh
  change (S.card:ℝ) ≤ 1+2*T^3+G*(1+8*Z*(T^4)^2+B+8*Z*T^4*B) at hh
  change Z*(T^4)^2 ≤ 5*A*T^3 at h6
  change Z*T^4*B ≤ 5*A*(T^3+B) at h7
  have hT3 : 1 ≤ T^3 := one_le_pow₀ hT
  have hT3' : T^3 ≤ A*T^3 := le_mul_of_one_le_left (by positivity) hA
  have hB' : B ≤ A*B := le_mul_of_one_le_left hB.le hA
  have hbracket : 1+8*Z*(T^4)^2+B+8*Z*T^4*B ≤ 82*A*(T^3+B) := by
    linarith only [h6,h7,hT3,hT3',hB',mul_nonneg hA0.le hB.le]
  have hG1 : T^3 ≤ G*(A*T^3) := hT3'.trans (le_mul_of_one_le_left (by positivity) hG)
  have hGB : 0 ≤ G*(A*B) := mul_nonneg (zero_le_one.trans hG) (mul_nonneg hA0.le hB.le)
  linarith only [hh,mul_le_mul_of_nonneg_left hbracket (zero_le_one.trans hG),hT3,hG1,hGB]

/-- The ordered collision count of the *actual* derivative samples is at most a
constant times the critical length times two logarithms, uniformly in the lower
derivatives. The comparison constant for the fifth derivative may be arbitrary. -/
theorem fifth_critical_collision_count (k j₀ : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hA' : 2*A+2 ≤ (2:ℝ)^j₀) (S : Finset ℤ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ t, f 5 t ∈ Set.Icc (1/((2:ℝ)^k)^16) (A*(1/((2:ℝ)^k)^16)))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ ((2:ℝ)^k)^7) :
    let T := (2:ℝ)^k
    let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
    let box := derivativeCell (f 2) (f 4) (1/T^6) (1/(24*T^12))
    (((S ×ˢ S).filter (fun p => box p.1 = box p.2)).card:ℝ) ≤
      (S.card:ℝ)+600*G*A*T^7 := by
  let T := (2:ℝ)^k
  let G := ((4*k:ℕ)+1:ℝ)*(1+2*((j₀+5*k:ℕ)+1:ℝ))*(400*A^2)
  let H := (2^k:ℕ)^4
  let U := Ico (1:ℤ) H
  let D := fun (h : ℤ) (j : ℕ) (x : ℝ) => f j (x+h)-f j x
  let E := fun h : ℤ => S.filter (fun x : ℤ => ∃ z : ℤ, |D h 2 x-z| < 1/T^6)
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hA0 := zero_lt_one.trans_le hA
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 1 ≤ H := Nat.succ_le_of_lt (by dsimp [H]; positivity)
  have hHT : (H:ℝ) = T^4 := by simp [H,T]
  have hD (h : ℤ) (j : ℕ) (hj : j < 5) (x : ℝ) : HasDerivAt (D h j) (D h (j+1) x) x := by
    have ha : HasDerivAt (fun z : ℝ => f j (z+h)) (f (j+1) (x+h)) x := by
      simpa [Function.comp_def] using (hf j hj (x+h)).comp x ((hasDerivAt_id x).add_const (h:ℝ))
    exact ha.sub (hf j hj x)
  have hcount (h : ℤ) (hh : h ∈ U) : ((E h).card:ℝ) ≤ 100*G*A*(T^3+T^5*shiftInvRoot h) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hh
    have h1R : (1:ℝ) ≤ h := by exact_mod_cast h1
    have h2R : (h:ℝ) ≤ T^4 := by rw [←hHT]; exact_mod_cast h2.le
    have hpos : (0:ℝ) < h := zero_lt_one.trans_le h1R
    let s := Real.sqrt (h:ℝ)
    have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt h1R
    have hsT : s ≤ T^2 := by
      have hs4 : Real.sqrt (T^4) = T^2 := by rw [show T^4=(T^2)^2 by ring,Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt h2R).trans_eq hs4
    have hs2 : s^2 = (h:ℝ) := Real.sq_sqrt hpos.le
    let nearest := fun x : ℤ => if hx : x ∈ E h then (mem_filter.mp hx).2.choose else 0
    have hn (x : ℤ) (hx : x ∈ E h) : |D h 2 x-(nearest x:ℝ)| ≤ 1/T^6 := by
      simpa [nearest,hx] using (mem_filter.mp hx).2.choose_spec.le
    have he (x : ℝ) : D h 4 x ∈ Set.Icc (s^2/T^16) (A*(s^2/T^16)) := by
      have h := quadratic_difference_curvature (x := x) hpos (fun t _ => hf 4 (by decide) t)
        (fun t _ => h5 t)
      rw [hs2]
      convert h using 2 <;> ring
    have hc := critical_curve_count k j₀ hA hA' hs hsT (E h) nearest (D h 2) (D h 3) (D h 4)
      (hD h 2 (by decide)) (hD h 3 (by decide)) he hn
      (fun x hx y hy => hdiam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    simpa only [T,G,shiftInvRoot,s,div_eq_mul_inv,one_mul] using hc
  have hg (t : ℝ) : ∃ u, HasDerivAt (f 4) u t ∧ 1/T^16 ≤ u := ⟨f 5 t,hf 4 (by decide) t,(h5 t).1⟩
  have hcut : 12*(1/(24*T^12))/(1/T^16) < (H:ℝ) := by
    rw [hHT,show 12*(1/(24*T^12))/(1/T^16) = T^4/2 by field_simp; ring]
    linarith only [show 0 < T^4 by positivity]
  have hh := derivative_cell_collision_bound S (f 2) (f 4) (δ := 1/T^6)
    (by positivity) (by positivity) (by positivity) hg H hcut
  have hcard : (U.card:ℝ) ≤ T^4 := by
    rw [←hHT]; dsimp [U]; rw [Int.card_Ico]
    exact_mod_cast (show ((H:ℤ)-1).toNat ≤ H by omega)
  have hm := shiftMean_invRoot H hH
  change (∑ h ∈ U, shiftInvRoot h)/(H:ℝ) ≤ _ at hm
  have hH0 : 0 < (H:ℝ) := by exact_mod_cast hH
  have hsum : ∑ h ∈ U, shiftInvRoot h ≤ 2*T^2 := by
    apply ((div_le_iff₀ hH0).mp hm).trans_eq
    rw [hHT,show T^4=(T^2)^2 by ring,Real.sqrt_sq (by positivity)]
    field_simp
  have hhalf : ∑ h ∈ U, ((E h).card:ℝ) ≤ 300*G*A*T^7 := by
    apply (sum_le_sum hcount).trans
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    have htwo := mul_le_mul_of_nonneg_left hsum (show 0 ≤ T^5 by positivity)
    have hone := mul_le_mul_of_nonneg_right hcard (show 0 ≤ T^3 by positivity)
    have hnorm : (U.card:ℝ)*T^3+T^5*(∑ h ∈ U,shiftInvRoot h) ≤ 3*T^7 := by
      linarith only [htwo,hone]
    linarith only [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 100*G*A by positivity)]
  dsimp only at hh ⊢
  have hr := (Nat.cast_le (α := ℝ)).mpr hh
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at hr
  change _ ≤ (S.card:ℝ)+600*G*A*T^7
  change _ ≤ (S.card:ℝ)+2*∑ h ∈ U, ((E h).card:ℝ) at hr
  linarith only [hr,hhalf]

end
end RivatSargos2001
