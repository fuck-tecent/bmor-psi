import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftCRT

namespace LiftTail
open Finset

theorem lowerVia {t X Q A : ℕ} {P B : Finset ℕ}
    (hit' : ∀ {x y r : ℕ}, x ∈ Finset.Icc X (2*X) → y ∈ Finset.Icc X (2*X) →
      Nat.mod x Q = Nat.mod r Q → Nat.mod y Q = Nat.mod (A+Q-r) Q → r<Q → (∃ p∈P, 2*r ≡ A [MOD p]) → Loss (x+y) x)
    (hX : 3 ≤ X) (hg : Good t Q P A B) (ap : AP X Q) :
    (B.card:ℝ) * ((X:ℝ)/(10*Q*Real.log X))^2 ≤ ∑ N ∈ targets X Q A, ((T N).card:ℝ) := by
  classical
  let blocks (r : ℕ) := (lowP X Q r) ×ˢ (lowP X Q (A+Q-r))
  let F : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2.1+z.2.2,z.2.1⟩
  have count : (B.sigma blocks).card ≤ ((targets X Q A).sigma T).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨r,x,y⟩ hr
      obtain ⟨rb,xy⟩ := mem_sigma.mp hr
      obtain ⟨rl,_,_,bad⟩ := hg.2 r rb
      obtain ⟨xp,yp⟩ := mem_product.mp xy
      obtain ⟨xb,xp,xr⟩ := mem_filter.mp xp
      obtain ⟨yb,yp,yr⟩ := mem_filter.mp yp
      change Nat.Prime x at xp
      change Nat.Prime y at yp
      have u : X ≤ x ∧ x ≤ 2*X := mem_Icc.mp xb
      have v : X ≤ y ∧ y ≤ 2*X := mem_Icc.mp yb
      have eq : Nat.mod (x+y) Q = Nat.mod A Q := by
        have c := Nat.ModEq.add (show x ≡ r [MOD Q] from xr) (show y ≡ A+Q-r [MOD Q] from yr)
        rw [show r+(A+Q-r)=A+Q by omega] at c
        exact c.trans (show A+Q ≡ A [MOD Q] from Nat.add_mod_right A Q)
      have even : Even (x+y) :=
        (xp.odd_of_ne_two (by omega)).add_odd (yp.odd_of_ne_two (by omega))
      change (⟨x+y,x⟩ : Σ _ : ℕ, ℕ) ∈ (targets X Q A).sigma T
      rw [mem_sigma]
      change x+y ∈ targets X Q A ∧ x ∈ T (x+y)
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,even,eq⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,xp,
          by simpa only [Nat.add_sub_cancel_left] using yp⟩,hit' xb yb xr yr rl bad⟩⟩
    · rintro ⟨r,x,y⟩ hr ⟨s,a,b⟩ hs h
      have e : x+y=a+b := congrArg Sigma.fst h
      have f : x=a := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) h
      subst a
      have g : y=b := by omega
      subst b
      obtain ⟨rb,xy⟩ := mem_sigma.mp hr
      obtain ⟨sb,ab⟩ := mem_sigma.mp hs
      have h1 : Nat.mod x Q = Nat.mod r Q := (mem_filter.mp (mem_product.mp xy).1).2.2
      have h2 : Nat.mod x Q = Nat.mod s Q := (mem_filter.mp (mem_product.mp ab).1).2.2
      have j := h1.trans (Nat.mod_eq_of_lt (hg.2 r rb).1)
      have k := h2.trans (Nat.mod_eq_of_lt (hg.2 s sb).1)
      rw [j.symm.trans k]
  have ne : 0 ≤ (X:ℝ)/(10*Q*Real.log X) := by
    have l : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  have cnt : ((B.sigma blocks).card:ℝ) ≤ (((targets X Q A).sigma T).card:ℝ) :=
    Nat.cast_le.mpr count
  rw [card_sigma,card_sigma,Nat.cast_sum,Nat.cast_sum] at cnt
  apply le_trans _ cnt
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r hr
  obtain ⟨_,u,v,_⟩ := hg.2 r hr
  unfold blocks
  rw [sq,card_product,Nat.cast_mul]
  exact mul_le_mul (ap.2 r u).1 (ap.2 _ v).1 ne (by positivity)

theorem lower {t X Q A : ℕ} {P B : Finset ℕ} (hp : Params t Q P) (ha : Root P A)
    (hx : X=2^(t^4)) (hX : 3 ≤ X) (_hQ : 1 ≤ Q) (hg : Good t Q P A B) (ap : AP X Q) :
    (B.card:ℝ) * ((X:ℝ)/(10*Q*Real.log X))^2 ≤ ∑ N ∈ targets X Q A, ((T N).card:ℝ) :=
  lowerVia (P:=P) (fun {_ _ _} => hit hp ha hx) hX hg ap

end LiftTail
