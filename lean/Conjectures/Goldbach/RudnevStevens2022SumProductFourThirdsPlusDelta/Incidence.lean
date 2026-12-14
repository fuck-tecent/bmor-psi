import Conjectures.Goldbach.SzemerediTrotter1983PointLineIncidences

namespace RudnevStevens

noncomputable section

/-- Differences in C, each weighted by at least T product representations of a. -/
theorem product_difference_incidence
    (A B C P Q : Finset ℝ) (T : ℕ)
    (hrep : ∀ a ∈ A, T ≤ ((P ×ˢ Q).filter (fun z => z.1 * z.2 = a)).card) :
    T * ((A ×ˢ B).filter (fun z => z.1 - z.2 ∈ C)).card ≤
    (((Q ×ˢ B) ×ˢ (P ×ˢ C.image Neg.neg)).filter
      (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card := by
  classical
  let W := (A ×ˢ B).filter (fun z => z.1 - z.2 ∈ C)
  let rep := fun ab : ℝ × ℝ => (P ×ˢ Q).filter (fun z => z.1 * z.2 = ab.1)
  let lift := W.sigma rep
  have hcount : T * W.card ≤ lift.card := by
    rw [show lift.card = ∑ ab ∈ W, (rep ab).card from Finset.card_sigma _ _]
    calc
      _ = ∑ _ab ∈ W, T := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun ab hab =>
        hrep ab.1 (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  refine hcount.trans (Finset.card_le_card_of_injOn
    (fun z : Σ _ : ℝ × ℝ, ℝ × ℝ => ((z.2.2,z.1.2), (z.2.1, -(z.1.1-z.1.2))))
    ?_ ?_)
  · rintro ⟨⟨a,b⟩,p,q⟩ hz
    have hab := (Finset.mem_sigma.mp hz).1
    have hpq := (Finset.mem_sigma.mp hz).2
    change (a,b) ∈ (A ×ˢ B).filter _ at hab
    change (p,q) ∈ (P ×ˢ Q).filter _ at hpq
    obtain ⟨hab, hc⟩ := Finset.mem_filter.mp hab
    obtain ⟨hpq, he⟩ := Finset.mem_filter.mp hpq
    change p * q = a at he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hpq).2,(Finset.mem_product.mp hab).2⟩,
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hpq).1, Finset.mem_image_of_mem _ hc⟩⟩, ?_⟩
    change b = p * q + -(a-b)
    linarith
  · rintro ⟨⟨a,b⟩,p,q⟩ _ ⟨⟨a',b'⟩,p',q'⟩ _ heq
    change ((q,b), (p,-(a-b))) = ((q',b'), (p',-(a'-b'))) at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl,rfl⟩,rfl,hd⟩ := heq
    have ha : a = a' := by linarith
    subst a'
    rfl

theorem product_difference_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B C P Q : Finset ℝ) (T : ℕ),
      (∀ a ∈ A, T ≤ ((P ×ˢ Q).filter (fun z => z.1 * z.2 = a)).card) →
      (T : ℝ) * (((A ×ˢ B).filter (fun z => z.1 - z.2 ∈ C)).card : ℝ) ≤
        c * ((((Q.card : ℝ) * (B.card : ℝ)) ^ ((2 : ℝ) / 3)) *
              (((P.card : ℝ) * (C.card : ℝ)) ^ ((2 : ℝ) / 3)) +
              (Q.card : ℝ) * B.card + (P.card : ℝ) * C.card) := by
  classical
  obtain ⟨c,hc,hst⟩ := Conjectures.Goldbach.SzemerediTrotter1983PointLineIncidences
  refine ⟨c,hc,?_⟩
  intro A B C P Q T hrep
  have hlift := product_difference_incidence A B C P Q T hrep
  have hst' := hst (Q ×ˢ B) (P ×ˢ C.image Neg.neg)
  rw [Finset.card_product, Finset.card_product,
      Finset.card_image_of_injective _ neg_injective] at hst'
  push_cast at hst'
  exact le_trans (by exact_mod_cast hlift) hst'

end

end RudnevStevens
namespace RudnevStevens

noncomputable section

private theorem grid_trivial (Q B : Finset ℝ) (L : Finset (ℝ × ℝ))
    (hnz : ∀ l ∈ L, l.1 ≠ 0) :
    (((Q ×ˢ B) ×ˢ L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card ≤
      min Q.card B.card * L.card := by
  classical
  let I := ((Q ×ˢ B) ×ˢ L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)
  have hq : I.card ≤ (Q ×ˢ L).card := by
    apply Finset.card_le_card_of_injOn (fun z => (z.1.1, z.2))
    · intro z hz
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm.1).1, hm.2⟩
    · rintro ⟨⟨x,y⟩,l⟩ hz ⟨⟨x',y'⟩,l'⟩ hz' h
      change (x,l) = (x',l') at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hy := (Finset.mem_filter.mp hz).2
      have hy' := (Finset.mem_filter.mp hz').2
      have e : y = y' := hy.trans hy'.symm
      simp [e]
  have hb : I.card ≤ (B ×ˢ L).card := by
    apply Finset.card_le_card_of_injOn (fun z => (z.1.2, z.2))
    · intro z hz
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm.1).2, hm.2⟩
    · rintro ⟨⟨x,y⟩,l⟩ hz ⟨⟨x',y'⟩,l'⟩ hz' h
      change (y,l) = (y',l') at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hy := (Finset.mem_filter.mp hz).2
      have hy' := (Finset.mem_filter.mp hz').2
      have he := hy.symm.trans hy'
      have hl := hnz _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
      have hx : x = x' := mul_left_cancel₀ hl (add_right_cancel he)
      simp [hx]
  rw [Finset.card_product] at hq hb
  rcases le_total Q.card B.card with h | h
  · simpa [min_eq_left h] using hq
  · simpa [min_eq_right h] using hb

private theorem le_two_thirds {x y : ℝ} (hy : 0 ≤ y) (h : x^3 ≤ y^2) :
    x ≤ y^((2:ℝ)/3) := by
  have hr : (y^((2:ℝ)/3))^3 = y^2 := by
    rw [← Real.rpow_mul_natCast hy]
    norm_num
  rw [← hr] at h
  exact (Odd.pow_le_pow (by decide : Odd 3)).mp h

/-- Equation (7) of Rudnev and Stevens for nonzero product factors P. -/
theorem product_difference_two_thirds :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B C P Q : Finset ℝ) (T : ℕ),
      (∀ p ∈ P, p ≠ 0) →
      P.card * C.card ≤ (Q.card * B.card)^2 →
      (∀ a ∈ A, T ≤ ((P ×ˢ Q).filter (fun z => z.1 * z.2 = a)).card) →
      (T : ℝ) * (((A ×ˢ B).filter (fun z => z.1 - z.2 ∈ C)).card : ℝ) ≤
        c * (((Q.card : ℝ)*B.card*((P.card : ℝ)*C.card))^((2:ℝ)/3)) := by
  classical
  obtain ⟨c,hc,hst⟩ := product_difference_bound
  refine ⟨max 1 (3*c), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro A B C P Q T hnz hline hrep
  let g : ℝ := (Q.card : ℝ)*B.card
  let l : ℝ := (P.card : ℝ)*C.card
  let m : ℝ := min (Q.card : ℝ) B.card
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hlg : l ≤ g^2 := by dsimp [l,g]; exact_mod_cast hline
  let D := ((A ×ˢ B).filter (fun z => z.1 - z.2 ∈ C)).card
  change (T:ℝ)*D ≤ _*(g*l)^_
  have hgln := mul_nonneg hg hl
  rcases le_total g (l^2) with hgl | hsmall
  · have h := hst A B C P Q T hrep
    change (T:ℝ)*D ≤ c*(g^((2:ℝ)/3)*l^((2:ℝ)/3)+g+l) at h
    rw [← Real.mul_rpow hg hl] at h
    have hgp : g ≤ (g*l)^((2:ℝ)/3) := by
      apply le_two_thirds hgln
      calc g^3 = g^2*g := by ring
           _ ≤ g^2*l^2 := by gcongr
           _ = (g*l)^2 := by ring
    have hlp : l ≤ (g*l)^((2:ℝ)/3) := by
      apply le_two_thirds hgln
      calc l^3 = l*l^2 := by ring
           _ ≤ g^2*l^2 := by gcongr
           _ = (g*l)^2 := by ring
    have hmax := le_max_right 1 (3*c)
    have hp := Real.rpow_nonneg hgln ((2:ℝ)/3)
    calc (T:ℝ)*D ≤ _ := h
         _ ≤ 3*c*(g*l)^((2:ℝ)/3) := by nlinarith only [mul_le_mul_of_nonneg_left hgp hc.le, mul_le_mul_of_nonneg_left hlp hc.le]
         _ ≤ _ := mul_le_mul_of_nonneg_right hmax hp
  · have hi := product_difference_incidence A B C P Q T hrep
    have ht := grid_trivial Q B (P ×ˢ C.image Neg.neg) (fun z hz => hnz z.1 (Finset.mem_product.mp hz).1)
    have hs := hi.trans ht
    rw [Finset.card_product, Finset.card_image_of_injective _ neg_injective] at hs
    have hcast : (T:ℝ)*D ≤ m*l := by dsimp [D,m,l]; exact_mod_cast hs
    have hm2 : m^2 ≤ g := by
      have hx : m ≤ (Q.card : ℝ) := min_le_left ..
      have hy : m ≤ (B.card : ℝ) := min_le_right ..
      calc m^2 = m*m := by ring
           _ ≤ _ := mul_le_mul hx hy hm (by positivity)
    have hml : m*l ≤ g := by nlinarith only [sq_nonneg (m-l), hm2, hsmall]
    have hcub : (m*l)^3 ≤ (g*l)^2 := by
      calc (m*l)^3 = (m^2*(m*l))*l^2 := by ring
           _ ≤ (g*g)*l^2 := by gcongr
           _ = (g*l)^2 := by ring
    have hmax := le_max_left 1 (3*c)
    exact hcast.trans ((le_two_thirds hgln hcub).trans (le_mul_of_one_le_left (Real.rpow_nonneg hgln _) hmax))

end

end RudnevStevens

namespace RudnevStevens

open Finset

noncomputable section

def differenceFiber (A B : Finset ℝ) (d : ℝ) := (A ×ˢ B).filter fun z => z.1-z.2=d

def differenceSupport (A B : Finset ℝ) := (A ×ˢ B).image fun z => z.1-z.2

private theorem degree_le_card (A B : Finset ℝ) (d : ℝ) : (differenceFiber A B d).card ≤ A.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' h
    change x=x' at h
    subst x'
    have e := (mem_filter.mp hxy).2.trans (mem_filter.mp hxy').2.symm
    change x-y=x-y' at e
    simp [show y=y' by linarith]

private theorem weighted_lower (A B C : Finset ℝ) (k : ℕ)
    (hk : ∀ d ∈ C, k ≤ (differenceFiber A B d).card) :
    k*C.card ≤ ((A ×ˢ B).filter (fun z => z.1-z.2 ∈ C)).card := by
  classical
  let W := (A ×ˢ B).filter fun z => z.1-z.2 ∈ C
  have hm : (W : Set (ℝ × ℝ)).MapsTo (fun z => z.1-z.2) C := fun z hz => (mem_filter.mp hz).2
  change _ ≤ W.card
  rw [card_eq_sum_card_fiberwise hm]
  calc k*C.card = ∑ _d ∈ C, k := by simp [Nat.mul_comm]
       _ ≤ _ := by
         apply sum_le_sum
         intro d hd
         apply (hk d hd).trans
         apply card_le_card
         intro z hz
         have h := mem_filter.mp hz
         exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.1, h.2 ▸ hd⟩,h.2⟩

/-- The weak third-moment estimate, valid for any collection of rich differences. -/
theorem rich_difference_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B C P Q : Finset ℝ) (T k : ℕ),
      (∀ p ∈ P, p ≠ 0) →
      P.card*C.card ≤ (Q.card*B.card)^2 →
      (∀ a ∈ A, T ≤ ((P ×ˢ Q).filter (fun z => z.1*z.2=a)).card) →
      (∀ d ∈ C, k ≤ (differenceFiber A B d).card) →
      ((T:ℝ)*k)^3*(C.card:ℝ) ≤ c*((P.card:ℝ)*Q.card*B.card)^2 := by
  classical
  obtain ⟨c,hc,H⟩ := product_difference_two_thirds
  refine ⟨c^3,by positivity,?_⟩
  intro A B C P Q T k hnz hsize hrep hrich
  obtain hC | hC := eq_or_lt_of_le (Nat.zero_le C.card)
  · simp [← hC]
    positivity
  have hCpos : 0 < (C.card:ℝ) := by exact_mod_cast hC
  have hlow := Nat.mul_le_mul_left T (weighted_lower A B C k hrich)
  have hinc := H A B C P Q T hnz hsize hrep
  have hmid : ((T:ℝ)*k)*(C.card:ℝ) ≤ _ := (by
    rw [mul_assoc]
    exact_mod_cast hlow : ((T:ℝ)*k)*(C.card:ℝ) ≤ (T:ℝ)*(((A ×ˢ B).filter (fun z => z.1-z.2 ∈ C)).card:ℝ)) |>.trans hinc
  have h3 := pow_le_pow_left₀ (by positivity) hmid 3
  rw [mul_pow c, ← Real.rpow_mul_natCast (by positivity)] at h3
  norm_num at h3
  apply (le_of_mul_le_mul_right (a := (C.card:ℝ)^2) _ (by positivity))
  convert h3 using 1 <;> ring

/-- Equation (8) with an explicit number of dyadic levels, also valid for singleton sets. -/
theorem cubic_difference_energy :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B P Q : Finset ℝ) (T : ℕ),
      (∀ p ∈ P, p ≠ 0) →
      P.card*A.card ≤ Q.card^2*B.card →
      (∀ a ∈ A, T ≤ ((P ×ˢ Q).filter (fun z => z.1*z.2=a)).card) →
      (T:ℝ)^3 * (∑ d ∈ differenceSupport A B, ((differenceFiber A B d).card:ℝ)^3) ≤
        c*((P.card:ℝ)*Q.card*B.card)^2*(Nat.log 2 A.card+1 : ℕ) := by
  classical
  obtain ⟨c,hc,H⟩ := rich_difference_bound
  refine ⟨8*c,by positivity,?_⟩
  intro A B P Q T hnz hsize hrep
  let D := differenceSupport A B
  let r := fun d => (differenceFiber A B d).card
  let K := range (Nat.log 2 A.card+1)
  let F := fun j => D.filter fun d => Nat.log 2 (r d) = j
  have hm : ∀ d ∈ D, Nat.log 2 (r d) ∈ K := by
    intro d _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (degree_le_card A B d)))
  have hpart : (∑ j ∈ K, ∑ d ∈ F j, (r d:ℝ)^3) = ∑ d ∈ D, (r d:ℝ)^3 :=
    sum_fiberwise_of_maps_to hm _
  change (T:ℝ)^3 * (∑ d ∈ D, (r d:ℝ)^3) ≤ _
  rw [← hpart, mul_sum]
  have hband (j : ℕ) (d : ℝ) (hd : d ∈ F j) : 2^j ≤ r d ∧ r d ≤ 2*2^j := by
    obtain ⟨hd,hh⟩ := mem_filter.mp hd
    obtain ⟨z,hz,e⟩ := mem_image.mp hd
    have hpos : 0 < r d := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩⟩
    rw [← hh]
    exact ⟨Nat.pow_log_le_self 2 hpos.ne',by simpa only [pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r d)).le⟩
  have hlevel (j : ℕ) :
      (T:ℝ)^3 * (∑ d ∈ F j, (r d:ℝ)^3) ≤ 8*c*((P.card:ℝ)*Q.card*B.card)^2 := by
    have hcard : (F j).card ≤ A.card*B.card := by
      calc _ ≤ D.card := card_filter_le _ _
           _ ≤ (A ×ˢ B).card := card_image_le
           _ = _ := card_product _ _
    have hsz : P.card*(F j).card ≤ (Q.card*B.card)^2 := by
      calc _ ≤ P.card*(A.card*B.card) := Nat.mul_le_mul_left _ hcard
           _ = (P.card*A.card)*B.card := by ring
           _ ≤ (Q.card^2*B.card)*B.card := Nat.mul_le_mul_right _ hsize
           _ = _ := by ring
    have hrich := H A B (F j) P Q T (2^j) hnz hsz hrep (fun d hd => (hband j d hd).1)
    have hsum : (∑ d ∈ F j, (r d:ℝ)^3) ≤ (F j).card*(2*(2:ℝ)^j)^3 := by
      calc _ ≤ ∑ _d ∈ F j, (2*(2:ℝ)^j)^3 := by
             apply sum_le_sum
             intro d hd
             apply pow_le_pow_left₀ (by positivity)
             exact_mod_cast (hband j d hd).2
           _ = _ := by simp
    push_cast at hrich
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
         _ = 8 * (((T:ℝ)*2^j)^3*(F j).card) := by ring
         _ ≤ 8 * (c*((P.card:ℝ)*Q.card*B.card)^2) := by gcongr
         _ = _ := by ring
  calc _ ≤ ∑ _j ∈ K, 8*c*((P.card:ℝ)*Q.card*B.card)^2 := sum_le_sum (fun j _ => hlevel j)
       _ = _ := by simp [K, mul_comm]

end
end RudnevStevens
