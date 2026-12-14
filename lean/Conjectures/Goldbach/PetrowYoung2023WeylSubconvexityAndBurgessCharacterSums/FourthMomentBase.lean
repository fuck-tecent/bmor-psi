import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.CubeFreePart

-- Fourth-moment estimates adapted from the repository proof of
-- FixedModulusZeroClassSquare at revision 1dfedf0c4.

namespace GoldbachBurgessPrefix

open Finset

noncomputable section

variable {q : ℕ} [NeZero q]

def shortSum (χ : DirichletCharacter ℂ q) (B : ℕ) (x : ZMod q) : ℂ :=
  ∑ b ∈ range B,χ (x+((b+1:ℕ):ZMod q))

end
end GoldbachBurgessPrefix

section
namespace GoldbachBurgess

open Finset GoldbachBurgessPrefix
open scoped ComplexConjugate

noncomputable section

def balancedTerm (i : Fin 4) (z : ℂ) : ℂ :=
  if (i:ℕ)<2 then z else conj z

theorem balancedTerm_mul (i : Fin 4) (z w : ℂ) :
    balancedTerm i (z*w) = balancedTerm i z*balancedTerm i w := by
  unfold balancedTerm
  split <;> simp_all

def completeBalancedCorrelation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : Fin 4 → ℤ) : ℂ :=
  ∑ x : ZMod q, ∏ i, balancedTerm i (χ (x-(a i:ZMod q)))

theorem fourthMoment_le_sum_balancedCorrelation {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℕ) :
    (∑ x : ZMod q, ‖shortSum χ B x‖^4) ≤
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 => range B),
        ‖completeBalancedCorrelation χ (fun i => -((a i+1:ℕ):ℤ))‖ := by
  classical
  let C := fun a : Fin 4 → ℕ =>
    completeBalancedCorrelation χ (fun i => -((a i+1:ℕ):ℤ))
  have hsum (x : ZMod q) : (‖shortSum χ B x‖:ℂ)^4 =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 => range B),
        ∏ i,balancedTerm i (χ (x-( -((a i+1:ℕ):ℤ):ℤ))) := by
    rw [← prod_univ_sum (fun _ : Fin 4 => range B)
      (fun i b => balancedTerm i (χ (x-( -((b+1:ℕ):ℤ):ℤ)))),Fin.prod_univ_four]
    simp only [Int.cast_neg,sub_neg_eq_add,Int.cast_natCast,balancedTerm]
    norm_num
    simp only [← map_sum]
    have hs : (∑ b ∈ range B, χ (x+((b:ZMod q)+1))) = shortSum χ B x := by
      simp only [shortSum,Nat.cast_add,Nat.cast_one]
    simp only [hs]
    have h := Complex.mul_conj' (shortSum χ B x)
    linear_combination -( (‖shortSum χ B x‖:ℂ)^2 +
       shortSum χ B x * conj (shortSum χ B x)) * h
  have he : Complex.ofReal (∑ x : ZMod q, ‖shortSum χ B x‖^4) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 => range B), C a := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow,hsum]
    rw [sum_comm]
    rfl
  rw [← Real.norm_of_nonneg (sum_nonneg (fun x _ => pow_nonneg (norm_nonneg _) _)),
    ← Complex.norm_real,he]
  exact norm_sum_le _ _

end
end GoldbachBurgess
end

section
namespace GoldbachBurgess

open Finset DirichletCharacter

noncomputable section

private theorem crt_fst {m d : ℕ} [NeZero m] [NeZero d] (h : m.Coprime d)
    (z : ZMod (m*d)) : (ZMod.chineseRemainder h z).1 = (ZMod.cast z:ZMod m) := by
  let e := ZMod.chineseRemainder h
  change (e z).1 = _
  conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (Nat.dvd_mul_right m d)]
  simp

private theorem crt_snd {m d : ℕ} [NeZero m] [NeZero d] (h : m.Coprime d)
    (z : ZMod (m*d)) : (ZMod.chineseRemainder h z).2 = (ZMod.cast z:ZMod d) := by
  let e := ZMod.chineseRemainder h
  change (e z).2 = _
  conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (Nat.dvd_mul_left d m)]
  simp

private theorem crt_lift_eval {m d : ℕ} [NeZero m] [NeZero d] (h : m.Coprime d)
    (χ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ d) (y : ZMod (m*d)) :
    (χ.changeLevel (Nat.dvd_mul_right m d) * ξ.changeLevel (Nat.dvd_mul_left d m)) y =
      χ ((ZMod.chineseRemainder h y).1) * ξ ((ZMod.chineseRemainder h y).2) := by
  let e := ZMod.chineseRemainder h
  change _ = χ (e y).1 * ξ (e y).2
  by_cases hy : IsUnit y
  · obtain ⟨v,rfl⟩ := hy
    rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,
      crt_fst h,crt_snd h]
  · rw [MulChar.map_nonunit _ hy]
    by_cases hm : IsUnit (e y).1
    · have hd : ¬IsUnit (e y).2 := fun hh => hy
        (by simpa using (Prod.isUnit_iff.mpr ⟨hm,hh⟩).map e.symm)
      simp [MulChar.map_nonunit ξ hd]
    · simp [MulChar.map_nonunit χ hm]

/-- Complete quartic correlations factor exactly over coprime moduli. -/
theorem completeBalancedCorrelation_crt {m d : ℕ} [NeZero m] [NeZero d] [NeZero (m*d)]
    (h : m.Coprime d) (χ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ d)
    (a : Fin 4 → ℤ) :
    completeBalancedCorrelation (χ.changeLevel (Nat.dvd_mul_right m d) *
      ξ.changeLevel (Nat.dvd_mul_left d m)) a =
      completeBalancedCorrelation χ a * completeBalancedCorrelation ξ a := by
  classical
  let e := ZMod.chineseRemainder h
  let f (x : ZMod m) := ∏ i, balancedTerm i (χ (x-(a i:ZMod m)))
  let g (x : ZMod d) := ∏ i, balancedTerm i (ξ (x-(a i:ZMod d)))
  unfold completeBalancedCorrelation
  calc
    _ = ∑ x : ZMod (m*d),f (e x).1 * g (e x).2 := by
      apply sum_congr rfl
      intro x _
      dsimp only [f,g]
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [crt_lift_eval h, balancedTerm_mul, map_sub, map_intCast]
      rfl
    _ = ∑ x : ZMod m × ZMod d,f x.1*g x.2 :=
      Equiv.sum_comp e.toEquiv (fun x : ZMod m × ZMod d => f x.1*g x.2)
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]

private def unitsCrt {m d : ℕ} (h : m.Coprime d) :
    (ZMod (m*d))ˣ ≃* (ZMod m)ˣ × (ZMod d)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private def crtLeft {m d : ℕ} (h : m.Coprime d)
    (χ : DirichletCharacter ℂ (m*d)) : DirichletCharacter ℂ m :=
  MulChar.ofUnitHom (χ.toUnitHom.comp ((unitsCrt h).symm.toMonoidHom.comp (MonoidHom.inl _ _)))

private def crtRight {m d : ℕ} (h : m.Coprime d)
    (χ : DirichletCharacter ℂ (m*d)) : DirichletCharacter ℂ d :=
  MulChar.ofUnitHom (χ.toUnitHom.comp ((unitsCrt h).symm.toMonoidHom.comp (MonoidHom.inr _ _)))

private theorem crtParts_spec {m d : ℕ} [NeZero m] [NeZero d]
    (h : m.Coprime d) (χ : DirichletCharacter ℂ (m*d)) :
    χ = (crtLeft h χ).changeLevel (Nat.dvd_mul_right m d)*
      (crtRight h χ).changeLevel (Nat.dvd_mul_left d m) := by
  apply MulChar.ext
  intro v
  rw [crt_lift_eval h]
  let e := unitsCrt h
  change χ (v:ZMod (m*d)) = crtLeft h χ ((e v).1:ZMod m) * crtRight h χ ((e v).2:ZMod d)
  simp only [crtLeft,crtRight,MulChar.ofUnitHom_coe,MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,MonoidHom.inl_apply,MonoidHom.inr_apply,MulChar.coe_toUnitHom]
  rw [←map_mul χ,←Units.val_mul,←map_mul]
  change χ (v:ZMod (m*d)) = χ (↑(e.symm (((e v).1,1)* (1,(e v).2))):ZMod (m*d))
  have he : (((e v).1,1)* (1,(e v).2))=e v := by ext <;> simp
  rw [he,e.symm_apply_apply]

theorem exists_primitive_balanced_crt_parts {m d : ℕ} [NeZero m] [NeZero d] [NeZero (m*d)]
    (h : m.Coprime d) (χ : DirichletCharacter ℂ (m*d))
    (hp : χ.IsPrimitive) :
    ∃ χ₁ : DirichletCharacter ℂ m, ∃ χ₂ : DirichletCharacter ℂ d,
      χ₁.IsPrimitive ∧ χ₂.IsPrimitive ∧
        ∀ a : Fin 4 → ℤ, completeBalancedCorrelation χ a =
          completeBalancedCorrelation χ₁ a*completeBalancedCorrelation χ₂ a := by
  let χ₁ := crtLeft h χ
  let χ₂ := crtRight h χ
  have hχ : χ = χ₁.changeLevel (Nat.dvd_mul_right m d)*χ₂.changeLevel (Nat.dvd_mul_left d m) :=
    crtParts_spec h χ
  have hcond := conductor_mul_dvd_lcm_conductor
    (χ₁.changeLevel (Nat.dvd_mul_right m d)) (χ₂.changeLevel (Nat.dvd_mul_left d m))
  rw [←hχ,hp,conductor_changeLevel,conductor_changeLevel] at hcond
  have hc₁ := Nat.le_of_dvd (NeZero.pos m) χ₁.conductor_dvd_level
  have hc₂ := Nat.le_of_dvd (NeZero.pos d) χ₂.conductor_dvd_level
  have h₁ := Nat.pos_of_ne_zero χ₁.conductor_ne_zero
  have h₂ := Nat.pos_of_ne_zero χ₂.conductor_ne_zero
  have hL := Nat.le_of_dvd (Nat.lcm_pos h₁ h₂) hcond
  have hP := hL.trans (Nat.lcm_le_mul h₁ h₂)
  refine ⟨χ₁,χ₂,?_,?_,?_⟩
  · refine le_antisymm hc₁ (le_of_not_gt (fun hlt => hP.not_gt ?_))
    exact (Nat.mul_le_mul_left _ hc₂).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (NeZero.pos d))
  · refine le_antisymm hc₂ (le_of_not_gt (fun hlt => hP.not_gt ?_))
    exact (Nat.mul_le_mul_right _ hc₁).trans_lt (Nat.mul_lt_mul_of_pos_left hlt (NeZero.pos m))
  · intro a
    rw [hχ,completeBalancedCorrelation_crt h]

end
end GoldbachBurgess
end

section
namespace GoldbachQuadraticCorrelation

open Finset
open scoped Classical

noncomputable section

def tupleBox (B : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => range B)

def solitary (a : Fin 4 → ℕ) (i : Fin 4) : Prop := ∀ j : Fin 4,j≠i → a j≠a i

private theorem has_partner_of_not_solitary {a : Fin 4 → ℕ} {i : Fin 4}
    (h : ¬solitary a i) : ∃ j : Fin 4,j≠i ∧ a j=a i := by
  unfold solitary at h
  push Not at h
  exact h

private theorem no_solitary_pairings {a : Fin 4 → ℕ} (h : ∀ i, ¬solitary a i) :
    (a 0=a 1 ∧ a 2=a 3) ∨ (a 0=a 2 ∧ a 1=a 3) ∨ (a 0=a 3 ∧ a 1=a 2) := by
  obtain ⟨a₀,h₀,he₀⟩ := has_partner_of_not_solitary (h 0)
  obtain ⟨a₁,h₁,he₁⟩ := has_partner_of_not_solitary (h 1)
  obtain ⟨a₂,h₂,he₂⟩ := has_partner_of_not_solitary (h 2)
  obtain ⟨a₃,h₃,he₃⟩ := has_partner_of_not_solitary (h 3)
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> simp_all

private theorem pairing_card_le (B : ℕ) {i j k l : Fin 4}
    (hcover : ∀ t : Fin 4,t=i ∨ t=j ∨ t=k ∨ t=l) :
    ((tupleBox B).filter (fun a => a i=a j ∧ a k=a l)).card ≤ B^2 := by
  classical
  let S := (tupleBox B).filter (fun a => a i=a j ∧ a k=a l)
  let f (a : Fin 4 → ℕ) := (a i,a k)
  have hmap : (S:Set (Fin 4 → ℕ)).MapsTo f ((range B ×ˢ range B : Finset (ℕ × ℕ)):Set (ℕ × ℕ)) := by
    intro a ha
    have hh := Fintype.mem_piFinset.mp (mem_filter.mp ha).1
    change (a i,a k)∈(range B ×ˢ range B : Finset (ℕ × ℕ))
    exact mem_product.mpr ⟨hh i,hh k⟩
  have hinj : (S:Set (Fin 4 → ℕ)).InjOn f := by
    intro a ha b hb he
    obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨_,hb₁,hb₂⟩ := mem_filter.mp hb
    have h₁ : a i=b i := congrArg Prod.fst he
    have h₂ : a k=b k := congrArg Prod.snd he
    funext t
    rcases hcover t with rfl|rfl|rfl|rfl
    · exact h₁
    · exact ha₁.symm.trans (h₁.trans hb₁)
    · exact h₂
    · exact ha₂.symm.trans (h₂.trans hb₂)
  simpa only [S,card_product,card_range,pow_two] using card_le_card_of_injOn f hmap hinj

/-- There are at most three pairings of four positions when all values occur
at least twice. -/
theorem no_solitary_card_le (B : ℕ) :
    ((tupleBox B).filter (fun a => ∀ i,¬solitary a i)).card ≤ 3*B^2 := by
  classical
  let A₀ := (tupleBox B).filter (fun a => a 0=a 1 ∧ a 2=a 3)
  let A₁ := (tupleBox B).filter (fun a => a 0=a 2 ∧ a 1=a 3)
  let A₂ := (tupleBox B).filter (fun a => a 0=a 3 ∧ a 1=a 2)
  have hsub : (tupleBox B).filter (fun a => ∀ i,¬solitary a i) ⊆ A₀∪A₁∪A₂ := by
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    rcases no_solitary_pairings h with h₀|h₁|h₂
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,h₀⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,h₁⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h₂⟩)
  have h₀ : A₀.card≤B^2 := pairing_card_le B (by decide)
  have h₁ : A₁.card≤B^2 := pairing_card_le B (by decide)
  have h₂ : A₂.card≤B^2 := pairing_card_le B (by decide)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    have h := card_union_le A₀ A₁
    omega))


end
end GoldbachQuadraticCorrelation
end

section
namespace GoldbachBurgess

open Finset GoldbachQuadraticCorrelation GoldbachBurgessPrefix
open scoped Classical

noncomputable section

private theorem dist_le_of_mem_range {u v B : ℕ} (hu : u<B) (hv : v<B) :
    Nat.dist u v ≤ B := by unfold Nat.dist; omega

private theorem count_dvd_dist_le {u B d : ℕ} (hu : u<B) (hd : 0<d) :
    (((range B).erase u).filter (fun v => d ∣ Nat.dist u v)).card ≤ 2*(B/d) := by
  classical
  let F := ((range B).erase u).filter (fun v => d ∣ Nat.dist u v)
  let g (v : ℕ) := (decide (v≤u),Nat.dist u v/d)
  let target := (univ:Finset Bool) ×ˢ Icc 1 (B/d)
  have hmap : (F:Set ℕ).MapsTo g target := by
    intro v hv
    obtain ⟨hv,hD⟩ := mem_filter.mp hv
    obtain ⟨hvu,hvB⟩ := mem_erase.mp hv
    have hDist := Nat.dist_pos_of_ne (Ne.symm hvu)
    apply mem_product.mpr
    refine ⟨mem_univ _,mem_Icc.mpr ⟨?_,Nat.div_le_div_right (dist_le_of_mem_range hu (mem_range.mp hvB))⟩⟩
    exact Nat.succ_le_iff.mpr (Nat.div_pos (Nat.le_of_dvd hDist hD) hd)
  have hinj : (F:Set ℕ).InjOn g := by
    intro v hv w hw he
    obtain ⟨_,hdv⟩ := mem_filter.mp hv
    obtain ⟨_,hdw⟩ := mem_filter.mp hw
    have hdE : Nat.dist u v = Nat.dist u w := by
      have h := congrArg (fun p : Bool × ℕ => p.2*d) he
      simpa only [g,Nat.div_mul_cancel hdv,Nat.div_mul_cancel hdw] using h
    have hs := congrArg Prod.fst he
    dsimp only [g] at hs
    by_cases hvu : v≤u
    · have hwu : w≤u := of_decide_eq_true (hs.symm.trans (decide_eq_true hvu))
      rw [Nat.dist_eq_sub_of_le_right hvu,Nat.dist_eq_sub_of_le_right hwu] at hdE
      omega
    · have hwu : ¬w≤u := of_decide_eq_false (hs.symm.trans (decide_eq_false hvu))
      rw [Nat.dist_eq_sub_of_le (le_of_not_ge hvu),Nat.dist_eq_sub_of_le (le_of_not_ge hwu)] at hdE
      omega
  have h := card_le_card_of_injOn g hmap hinj
  simpa only [F,target,card_product,card_univ,Fintype.card_bool,Nat.card_Icc,add_tsub_cancel_right] using h

/-- A fixed short interval supplies at most two nonzero displacements for
each given distance. Summing the gcd weights costs a divisor factor. -/
theorem sum_gcd_dist_le {q u B : ℕ} (hq : 0<q) (hu : u<B) :
    ∑ v ∈ (range B).erase u, (q.gcd (Nat.dist u v):ℝ) ≤
      2*(B:ℝ)*q.divisors.card := by
  classical
  let D (v : ℕ) := q.gcd (Nat.dist u v)
  let S := (range B).erase u
  have hmap : (S:Set ℕ).MapsTo D q.divisors := by
    intro v _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  change (∑ v∈S,(D v:ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ d∈q.divisors,2*(B:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd₀ := Nat.pos_of_mem_divisors hd
      have hsub : S.filter (fun v => D v=d) ⊆
          S.filter (fun v => d ∣ Nat.dist u v) := by
        intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hv,he ▸ Nat.gcd_dvd_right q (Nat.dist u v)⟩
      have hCard := (card_le_card hsub).trans (count_dvd_dist_le hu hd₀)
      have hconst : (∑ v ∈ S.filter (fun v => D v=d),(D v:ℝ)) =
          ((S.filter (fun v => D v=d)).card:ℝ)*(d:ℝ) := by
        rw [← nsmul_eq_mul,←sum_const]
        exact sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
      have hc : (((S.filter (fun v => D v=d)).card:ℕ):ℝ) ≤ 2*((B/d:ℕ):ℝ) := by
        exact_mod_cast hCard
      have hDivide : ((B/d:ℕ):ℝ)*(d:ℝ)≤B := by
        exact_mod_cast Nat.div_mul_le_self B d
      rw [hconst]
      calc
        _ ≤ (2*((B/d:ℕ):ℝ))*d := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)
        _ ≤ _ := by linarith only [hDivide]
    _ = _ := by simp [nsmul_eq_mul,mul_comm,mul_left_comm]

/-- The separable gcd weights over all tuples for one designated solitary
index cost no more than three copies of the displacement bound. -/
theorem solitary_full_gcd_sum_le {q : ℕ} (hq : 0<q) (B : ℕ) (i : Fin 4) :
    ∑ a ∈ (tupleBox B).filter (fun a=>solitary a i),
      ∏ j ∈ (univ : Finset (Fin 4)).erase i, (q.gcd (Nat.dist (a i) (a j)):ℝ) ≤
        (B:ℝ)*(2*(B:ℝ)*q.divisors.card)^3 := by
  classical
  let J := (univ : Finset (Fin 4)).erase i
  let G (u v : ℕ) : ℝ := (q.gcd (Nat.dist u v):ℝ)
  let W (u : ℕ) (j : Fin 4) (v : ℕ) : ℝ :=
    if j=i then if v=u then 1 else 0 else if v=u then 0 else G u v
  let P (a : Fin 4 → ℕ) := ∏ j∈J, G (a i) (a j)
  have hW (u : ℕ) (j : Fin 4) (v : ℕ) : 0≤W u j v := by dsimp [W,G]; split <;> split <;> positivity
  have hpoint (a : Fin 4 → ℕ) (ha : a ∈ (tupleBox B).filter (fun a=>solitary a i)) :
      P a ≤ ∑ u ∈ range B, ∏ j, W u j (a j) := by
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    have hu := Fintype.mem_piFinset.mp ha i
    have he : (∏ j, W (a i) j (a j)) = P a := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
      rw [show W (a i) i (a i)=1 by simp [W],one_mul]
      apply prod_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      simp [W,hji,hs j hji]
    rw [←he]
    exact single_le_sum (fun j _ => prod_nonneg fun k _=>hW j k (a k)) hu
  calc
    _ ≤ ∑ a∈(tupleBox B).filter (fun a=>solitary a i),
        ∑ u∈range B,∏ j,W u j (a j) := sum_le_sum hpoint
    _ ≤ ∑ a∈tupleBox B,∑ u∈range B,∏ j,W u j (a j) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun a _ _ => sum_nonneg fun u _ => prod_nonneg fun j _=>hW u j (a j))
    _ = ∑ u∈range B, ∏ j,∑ v∈range B,W u j v := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      exact sum_prod_piFinset (ι:=Fin 4) (range B) (W u)
    _ ≤ ∑ _∈range B,(2*(B:ℝ)*q.divisors.card)^3 := by
      apply sum_le_sum
      intro u hu
      rw [←Finset.mul_prod_erase univ _ (mem_univ i)]
      have hdiag : (∑ v∈range B,W u i v)=1 := by simp [W,hu]
      rw [hdiag,one_mul]
      have hb (j : Fin 4) (hj : j∈J) :
          ∑ v∈range B,W u j v ≤ 2*(B:ℝ)*q.divisors.card := by
        have hji := (mem_erase.mp hj).1
        rw [show (∑ v∈range B,W u j v)=∑ v∈(range B).erase u,G u v by
          rw [←sum_erase_add _ _ hu,show W u j u=0 by simp [W,hji],add_zero]
          exact sum_congr rfl (fun v hv=> by simp [W,hji,(mem_erase.mp hv).1])]
        exact sum_gcd_dist_le hq (mem_range.mp hu)
      have hcard : J.card=3 := by simp [J]
      rw [←hcard,←prod_const]
      exact prod_le_prod₀ (fun j _=>sum_nonneg fun v _=>hW u j v) hb
    _ = _ := by simp [nsmul_eq_mul]

theorem natAbs_negative_offsets (u v : ℕ) :
    ((-((u+1:ℕ):ℤ))-(-((v+1:ℕ):ℤ))).natAbs = Nat.dist u v := by
  have h : (-((u+1:ℕ):ℤ))-(-((v+1:ℕ):ℤ)) = (v:ℤ)-(u:ℤ) := by push_cast; ring
  rw [h]
  rcases le_total u v with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_le h,Nat.dist_eq_sub_of_le_right h]

theorem natGcd_prod_dvd_prod_natGcd {ι : Type*} (q : ℕ) (S : Finset ι) (f : ι→ℕ) :
    q.gcd (∏ j∈S,f j) ∣ ∏ j∈S,q.gcd (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact (show q.gcd (f i*(∏ j∈S,f j))∣q.gcd (f i)*q.gcd (∏ j∈S,f j) from
      gcd_mul_dvd_mul_gcd q (f i) _).trans (mul_dvd_mul_left _ ih)

theorem natGcd_prod_le_prod_natGcd {ι : Type*} {q : ℕ} (hq : 0<q) (S : Finset ι) (f : ι→ℕ) :
    q.gcd (∏ j∈S,f j) ≤ ∏ j∈S,q.gcd (f j) :=
  Nat.le_of_dvd (prod_pos (fun _ _=>Nat.gcd_pos_of_pos_left _ hq)) (natGcd_prod_dvd_prod_natGcd q S f)

theorem norm_completeBalancedCorrelation_le_nat {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : Fin 4 → ℤ) :
    ‖completeBalancedCorrelation χ a‖≤q := by
  unfold completeBalancedCorrelation
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : ZMod q,(1:ℝ) := by
      apply sum_le_sum
      intro x _
      rw [norm_prod]
      apply prod_le_one₀ (fun _ _=>norm_nonneg _)
      intro i _
      unfold balancedTerm
      split
      · exact χ.norm_le_one _
      · simpa only [Complex.norm_conj] using χ.norm_le_one (x-(a i:ZMod q))
    _ = _ := by simp [ZMod.card]

/-- Average the full gcd charged to a single isolated coordinate of each
quartic tuple. The three paired diagonals use the trivial complete bound. -/
theorem sum_balancedCorrelation_le_of_solitary_gcd {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℕ) {M : ℝ} (hM : 0≤M)
    (hCorr : ∀ a : Fin 4→ℕ, (∃ i,solitary a i) →
      ∃ i, solitary a i ∧ ‖completeBalancedCorrelation χ (fun j=>-((a j+1:ℕ):ℤ))‖ ≤
        M*(q.gcd (∏ j∈(univ:Finset (Fin 4)).erase i,Nat.dist (a i) (a j)):ℝ)) :
    (∑ a∈tupleBox B, ‖completeBalancedCorrelation χ (fun j=>-((a j+1:ℕ):ℤ))‖) ≤
      3*(q:ℝ)*(B:ℝ)^2+32*M*(q.divisors.card:ℝ)^3*(B:ℝ)^4 := by
  classical
  let S := tupleBox B
  let R (a : Fin 4 → ℕ) := fun i => -((a i+1:ℕ):ℤ)
  let W (a : Fin 4 → ℕ) (i : Fin 4) := ∏ j∈(univ:Finset (Fin 4)).erase i,
    (q.gcd (Nat.dist (a i) (a j)):ℝ)
  let D (a : Fin 4 → ℕ) : ℝ := if ∀ i, ¬solitary a i then (q:ℝ) else 0
  let U (a : Fin 4 → ℕ) (i : Fin 4) := if solitary a i then W a i else 0
  have hW (a : Fin 4 → ℕ) (i : Fin 4) : 0≤W a i := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hU (a : Fin 4 → ℕ) (i : Fin 4) : 0≤U a i := by
    dsimp only [U]
    split
    · exact hW a i
    · exact le_rfl
  have hpnt (a : Fin 4 → ℕ) : ‖completeBalancedCorrelation χ (R a)‖ ≤ D a+M*(∑ i,U a i) := by
    by_cases hd : ∀ i, ¬solitary a i
    · dsimp only [D]
      rw [ite_eq_left hd]
      exact (norm_completeBalancedCorrelation_le_nat χ _).trans
        (le_add_of_nonneg_right (mul_nonneg hM (sum_nonneg fun i _=>hU a i)))
    have hD : ∃ i,solitary a i := by push Not at hd; exact hd
    obtain ⟨i,hi,hcorr⟩ := hCorr a hD
    have hiU : W a i ≤ ∑ j,U a j := by
      have h := single_le_sum (s:=(univ:Finset (Fin 4))) (fun j _ => hU a j) (mem_univ i)
      simpa only [U,ite_eq_left hi] using h
    have hG : (q.gcd (∏ j∈(univ:Finset (Fin 4)).erase i,Nat.dist (a i) (a j)):ℝ)≤W a i := by
      unfold W
      exact_mod_cast natGcd_prod_le_prod_natGcd (NeZero.pos q)
        ((univ:Finset (Fin 4)).erase i) (fun j=>Nat.dist (a i) (a j))
    rw [show D a=0 by simp [D,hd],zero_add]
    exact hcorr.trans (mul_le_mul_of_nonneg_left (hG.trans hiU) hM)
  have hdiag : ∑ a∈S,D a ≤ 3*(q:ℝ)*(B:ℝ)^2 := by
    simp only [D,←sum_filter,sum_const,nsmul_eq_mul]
    have hc : (((S.filter (fun a=>∀ i,¬solitary a i)).card:ℕ):ℝ)≤3*(B:ℝ)^2 := by
      exact_mod_cast no_solitary_card_le B
    nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) q)]
  have hOff : ∑ a∈S,∑ i,U a i ≤ 4*(B:ℝ)*(2*(B:ℝ)*q.divisors.card)^3 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : Fin 4,(B:ℝ)*(2*(B:ℝ)*q.divisors.card)^3 := by
        apply sum_le_sum
        intro i _
        simpa only [U,←sum_filter] using (solitary_full_gcd_sum_le (NeZero.pos q) B i)
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  change (∑ a∈S,‖completeBalancedCorrelation χ (R a)‖) ≤ _
  refine (sum_le_sum (fun a _ => hpnt a)).trans ?_
  rw [sum_add_distrib,←mul_sum]
  exact (add_le_add hdiag (mul_le_mul_of_nonneg_left hOff hM)).trans_eq (by ring)

theorem fourthMoment_le_of_solitary_gcd {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℕ) {M : ℝ} (hM : 0≤M)
    (hCorr : ∀ a : Fin 4→ℕ, (∃ i,solitary a i) →
      ∃ i, solitary a i ∧ ‖completeBalancedCorrelation χ (fun j=>-((a j+1:ℕ):ℤ))‖ ≤
        M*(q.gcd (∏ j∈(univ:Finset (Fin 4)).erase i,Nat.dist (a i) (a j)):ℝ)) :
    (∑ x : ZMod q, ‖shortSum χ B x‖^4) ≤
      3*(q:ℝ)*(B:ℝ)^2+32*M*(q.divisors.card:ℝ)^3*(B:ℝ)^4 :=
  (fourthMoment_le_sum_balancedCorrelation χ B).trans
    (sum_balancedCorrelation_le_of_solitary_gcd χ B hM hCorr)

end
end GoldbachBurgess
end

section
namespace GoldbachBurgess

open scoped ArithmeticFunction.omega

theorem norm_completeBalancedCorrelation_sq_of_primePowers
    (a : Fin 4 → ℤ) (U V q : ℕ) [NeZero q]
    (h : ∀ p k : ℕ, p.Prime → 0<k → ∀ [NeZero (p^k)]
      (χ : DirichletCharacter ℂ (p^k)), χ.IsPrimitive →
      ‖completeBalancedCorrelation χ a‖^2 ≤
        64*(p^k:ℕ)*(Nat.gcd (p^k) U)*(Nat.gcd (p^k) V))
    (χ : DirichletCharacter ℂ q) (hc : χ.IsPrimitive) :
    ‖completeBalancedCorrelation χ a‖^2 ≤
      (64:ℝ)^(ω q)*q*(Nat.gcd q U)*(Nat.gcd q V) := by
  let P (n : ℕ) := ∀ [NeZero n] (ξ : DirichletCharacter ℂ n), ξ.IsPrimitive →
    ‖completeBalancedCorrelation ξ a‖^2 ≤
      (64:ℝ)^(ω n)*n*(Nat.gcd n U)*(Nat.gcd n V)
  have hAll : ∀ n, P n := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p k hp hk h0 ξ hξ
      simpa [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne'] using
        h p k hp hk ξ hξ
    · intro z
      exact (NeZero.ne 0 rfl).elim
    · intro z ξ hξ
      have hNorm : ‖completeBalancedCorrelation ξ a‖ ≤ 1 := by
        simpa using norm_completeBalancedCorrelation_le_nat ξ a
      simp only [show ω 1=0 by simp, pow_zero, Nat.cast_one, Nat.gcd_one_left, mul_one]
      nlinarith only [hNorm,norm_nonneg (completeBalancedCorrelation ξ a),
        mul_nonneg (norm_nonneg (completeBalancedCorrelation ξ a))
          (sub_nonneg.mpr hNorm)]
    · intro m n hm hn hmn ih₁ ih₂ z ξ hξ
      haveI : NeZero m := ⟨by omega⟩
      haveI : NeZero n := ⟨by omega⟩
      obtain ⟨ξ₁,ξ₂,h₁,h₂,hfact⟩ := exists_primitive_balanced_crt_parts hmn ξ hξ
      rw [hfact a,norm_mul,mul_pow,ArithmeticFunction.cardDistinctFactors_mul hmn,
        pow_add]
      have hg (T : ℕ) : (m*n).gcd T=m.gcd T*n.gcd T := by
        simpa only [Nat.gcd_comm] using hmn.gcd_mul T
      rw [hg U,hg V]
      have hB₁ := ih₁ ξ₁ h₁
      have hB₂ := ih₂ ξ₂ h₂
      have hh := mul_le_mul hB₁ hB₂ (by positivity) (by positivity)
      push_cast
      exact hh.trans_eq (by ring)
  exact hAll q χ hc

end GoldbachBurgess
end
section
namespace GoldbachBurgess

open Finset
open scoped Classical ComplexConjugate

noncomputable section

def rootDiffProduct (a : Fin 4 → ℤ) (i : Fin 4) : ℕ :=
  ∏ j ∈ (univ : Finset (Fin 4)).erase i, (a i-a j).natAbs

def isolated (a : Fin 4 → ℤ) (i : Fin 4) : Prop :=
  ∀ j, j≠i → a j≠a i

theorem rootDiffProduct_comp_perm (a : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rootDiffProduct (a ∘ π) i=rootDiffProduct a (π i) := by
  unfold rootDiffProduct
  refine prod_bij (fun j _ => π j) ?_ ?_ ?_ (fun j _ => rfl)
  · intro j hj
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (π.injective h),mem_univ _⟩
  · intro j hj k hk h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j,mem_erase.mpr ⟨?_,mem_univ _⟩,π.apply_symm_apply _⟩
    intro h
    exact (mem_erase.mp hj).1 ((π.apply_symm_apply j).symm.trans (congrArg π h))

theorem isolated_comp_perm (a : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    isolated (a ∘ π) i ↔ isolated a (π i) := by
  constructor
  · intro h j hj
    have hJ : π.symm j≠i := fun e => hj ((π.apply_symm_apply j).symm.trans (congrArg π e))
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (π.symm j) hJ
  · intro h j hj
    exact h (π j) (fun e => hj (π.injective e))

theorem rootDiffProduct_zero (a : Fin 4 → ℤ) :
    rootDiffProduct a 0=(a 0-a 1).natAbs*(a 0-a 2).natAbs*(a 0-a 3).natAbs := by
  rw [rootDiffProduct,show (univ : Finset (Fin 4)).erase 0 = {1,2,3} by decide]
  rw [prod_insert (show (1:Fin 4) ∉ ({2,3}:Finset (Fin 4)) by decide),
    prod_insert (show (2:Fin 4) ∉ ({3}:Finset (Fin 4)) by decide),prod_singleton]
  ring

theorem rootDiffProduct_one (a : Fin 4 → ℤ) :
    rootDiffProduct a 1=(a 1-a 0).natAbs*(a 1-a 2).natAbs*(a 1-a 3).natAbs := by
  rw [rootDiffProduct,show (univ : Finset (Fin 4)).erase 1 = {0,2,3} by decide]
  rw [prod_insert (show (0:Fin 4) ∉ ({2,3}:Finset (Fin 4)) by decide),
    prod_insert (show (2:Fin 4) ∉ ({3}:Finset (Fin 4)) by decide),prod_singleton]
  ring

private def frontTuplePerm (i : Fin 4) : Equiv.Perm (Fin 4) :=
  if (i:ℕ)<2 then Equiv.swap 0 i
  else ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 i)

private theorem frontTuplePerm_zero (i : Fin 4) : frontTuplePerm i 0=i := by
  fin_cases i <;> decide

private theorem frontTuplePerm_first {i : Fin 4} (hi : (i:ℕ)<2) (j : Fin 4) :
    ((frontTuplePerm i j:Fin 4):ℕ)<2 ↔ (j:ℕ)<2 := by
  fin_cases i <;> fin_cases j <;> first | decide | (exfalso; exact (by decide : ¬(_ : ℕ)<2) hi)

private theorem frontTuplePerm_second {i : Fin 4} (hi : ¬(i:ℕ)<2) (j : Fin 4) :
    ((frontTuplePerm i j:Fin 4):ℕ)<2 ↔ ¬(j:ℕ)<2 := by
  fin_cases i <;> fin_cases j <;> first | decide | (exfalso; exact hi (by decide))

theorem exists_front_perm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : Fin 4 → ℤ) (i : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4),
      π 0=i ∧ ‖completeBalancedCorrelation χ (a ∘ π)‖=‖completeBalancedCorrelation χ a‖ := by
  let π := frontTuplePerm i
  refine ⟨π,frontTuplePerm_zero i,?_⟩
  unfold completeBalancedCorrelation
  by_cases h : (i:ℕ)<2
  · congr 1
    apply sum_congr rfl
    intro x _
    rw [← Equiv.prod_comp π (fun j : Fin 4 => balancedTerm j (χ (x-(a j:ZMod q))))]
    apply prod_congr rfl
    intro j _
    simp only [balancedTerm,Function.comp_apply,π,frontTuplePerm_first h j]
  · rw [← Complex.norm_conj (∑ x : ZMod q,∏ j,balancedTerm j (χ (x-(a j:ZMod q))))]
    congr 1
    rw [map_sum]
    apply sum_congr rfl
    intro x _
    rw [map_prod]
    rw [← Equiv.prod_comp π (fun j : Fin 4 => conj (balancedTerm j (χ (x-(a j:ZMod q)))))]
    apply prod_congr rfl
    intro j _
    simp only [balancedTerm,Function.comp_apply,π,frontTuplePerm_second h j]
    by_cases hj : (j:ℕ)<2
    · simp only [ite_eq_left hj,ite_eq_right (not_not_intro hj),starRingEnd_self_apply]
    · simp only [ite_eq_right hj,ite_eq_left hj]

end
end GoldbachBurgess
end

section
namespace GoldbachBurgess

open Finset

noncomputable section

theorem is_singleton_mod_of_not_dvd_rootDiffProduct {p : ℕ}
    (a : Fin 4 → ℤ) (i : Fin 4) (h : ¬p∣rootDiffProduct a i) :
    ∀ j : Fin 4, j≠i → (a j:ZMod p) ≠ (a i:ZMod p) := by
  intro j hj he
  apply h
  have hd : (p:ℤ)∣a i-a j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,he,sub_self]
  have hd' : p∣(a i-a j).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact hd'.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hj,mem_univ _⟩))

private theorem norm_completeBalancedCorrelation_of_singleton_prime {p : ℕ} [Fact p.Prime]
    [NeZero p] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (a : Fin 4 → ℤ)
    (i : Fin 4) (hi : ∀ j : Fin 4, j ≠ i → (a j : ZMod p) ≠ (a i : ZMod p)) :
    ‖completeBalancedCorrelation χ a‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  let v (j : Fin 4) := (-(a j : ZMod p)).val
  let e (j : Fin 4) : Bool := decide (¬ (j : ℕ) < 2)
  have hv (j : Fin 4) : (v j : ZMod p) = -(a j : ZMod p) := ZMod.natCast_zmod_val _
  have huniq (j : Fin 4) (hj : j ≠ i) : (v j : ZMod p) ≠ (v i : ZMod p) := by
    rw [hv, hv]
    exact fun h => hi j hj (neg_injective h)
  have hEq : completeBalancedCorrelation χ a =
      Conjectures.Goldbach.PetrowYoungBurgessAux.complete_correlation χ v e := by
    unfold completeBalancedCorrelation Conjectures.Goldbach.PetrowYoungBurgessAux.complete_correlation
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.prod_congr rfl
    intro j _
    rw [hv, ← sub_eq_add_neg]
    by_cases hj : (j : ℕ) < 2
    · simp only [balancedTerm, e, hj, if_true, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false]
    · simp only [balancedTerm, e, hj, if_false, not_false_eq_true, decide_true, ite_true]
      rfl
  rw [hEq]
  simpa using Conjectures.Goldbach.PetrowYoungBurgessAux.prime_correlation_singleton
    (Fact.out : p.Prime) χ hχ v e i huniq

theorem norm_completeBalancedCorrelation_prime_sq_bound {p : ℕ} [Fact p.Prime] [NeZero p]
    (χ : DirichletCharacter ℂ p) (hχ : χ.IsPrimitive) (a : Fin 4 → ℤ) (i j : Fin 4) :
    ‖completeBalancedCorrelation χ a‖^2 ≤
      64*(p:ℝ)*(Nat.gcd p (rootDiffProduct a i))*(Nat.gcd p (rootDiffProduct a j)) := by
  let x := ‖completeBalancedCorrelation χ a‖
  let u := rootDiffProduct a i
  let v := rootDiffProduct a j
  have hp : p.Prime := Fact.out
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp₁ : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  have hχ₁ : χ≠1 := by
    intro he
    have hh := hχ
    rw [he,DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] at hh
    exact hp.ne_one hh.symm
  have hU : (1:ℝ)≤p.gcd u := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hp.pos
  have hV : (1:ℝ)≤p.gcd v := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hp.pos
  have hm (h : x≤4*Real.sqrt p) : x^2 ≤ 64*(p:ℝ)*(p.gcd u)*(p.gcd v) := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,Real.sq_sqrt hp₀.le] at hs
    refine hs.trans ?_
    calc
      _ ≤ 64*(p:ℝ)*1*1 := by nlinarith only [hp₀]
      _ ≤ _ := by gcongr
  by_cases hu : p∣u
  · by_cases hv : p∣v
    · have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_completeBalancedCorrelation_le_nat χ a) 2
      change x^2 ≤ 64*(p:ℝ)*(p.gcd u)*(p.gcd v)
      rw [Nat.gcd_eq_left_iff_dvd.mpr hu,Nat.gcd_eq_left_iff_dvd.mpr hv]
      have h : (0:ℝ)≤64*p-1 := by linarith only [hp₁]
      exact hs.trans (by nlinarith only [mul_nonneg (sq_nonneg (p:ℝ)) h])
    · exact hm (norm_completeBalancedCorrelation_of_singleton_prime χ hχ₁ a j
        (is_singleton_mod_of_not_dvd_rootDiffProduct a j hv))
  · exact hm (norm_completeBalancedCorrelation_of_singleton_prime χ hχ₁ a i
      (is_singleton_mod_of_not_dvd_rootDiffProduct a i hu))

end
end GoldbachBurgess
end

section
namespace GoldbachBurgess

open scoped ArithmeticFunction.omega

noncomputable section

def discriminantProduct (a : Fin 4 → ℤ) : ℤ :=
  (a 0-a 2)*(a 0-a 3)*(a 1-a 2)*(a 1-a 3)

def leftoverDifference (a : Fin 4 → ℤ) : ℤ := a 0-(a 2+a 3-a 1)

private theorem discriminantProduct_dvd (a : Fin 4 → ℤ) :
    (discriminantProduct a).natAbs ∣ rootDiffProduct a 0*rootDiffProduct a 1 := by
  refine ⟨(a 0-a 1).natAbs*(a 1-a 0).natAbs,?_⟩
  simp only [rootDiffProduct_zero,rootDiffProduct_one,discriminantProduct,Int.natAbs_mul]
  ring

private theorem leftoverDifference_dvd (a : Fin 4 → ℤ) (h : a 2=a 1 ∨ a 3=a 1) :
    (leftoverDifference a).natAbs ∣ rootDiffProduct a 0 := by
  rcases h with h | h
  · have hh : leftoverDifference a=a 0-a 3 := by dsimp [leftoverDifference]; rw [h]; ring
    rw [hh,rootDiffProduct_zero]
    exact dvd_mul_left _ _
  · have hh : leftoverDifference a=a 0-a 2 := by dsimp [leftoverDifference]; rw [h]; ring
    rw [hh,rootDiffProduct_zero, mul_assoc]
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)

private theorem le_gcd_of_dvd_gcd {q U V : ℕ} (hq : 0<q) (h : U∣V) :
    q.gcd U ≤ q.gcd V := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans h))

private theorem gcd_discriminantProduct_le (q : ℕ) (hq : 0<q) (a : Fin 4 → ℤ) :
    q.gcd (discriminantProduct a).natAbs ≤ q.gcd (rootDiffProduct a 0)*q.gcd (rootDiffProduct a 1) := by
  refine (le_gcd_of_dvd_gcd hq (discriminantProduct_dvd a)).trans ?_
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hq) (Nat.gcd_pos_of_pos_left _ hq))
    (gcd_mul_dvd_mul_gcd q _ _)

private theorem norm_sq_le_of_sqrt_products {x : ℝ} (hx : 0≤x) {q u v : ℕ}
    (hh : x≤8*Real.sqrt q*Real.sqrt u) (huv : u≤v) :
    x^2≤64*q*v := by
  have h := pow_le_pow_left₀ hx hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)] at h
  norm_num only [show (8:ℝ)^2=64 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast huv) (by positivity))

private theorem norm_le_of_sq_max_gcd {x : ℝ} {q U V : ℕ}
    (h : x^2 ≤ (64:ℝ)^(ω q)*q*(q.gcd U)*(q.gcd V)) :
    x ≤ (8:ℝ)^(ω q)*Real.sqrt q*(max (q.gcd U) (q.gcd V):ℕ) := by
  have hs : ((8:ℝ)^(ω q)*Real.sqrt q*(max (q.gcd U) (q.gcd V):ℕ))^2 =
      (64:ℝ)^(ω q)*q*(max (q.gcd U) (q.gcd V):ℕ)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,mul_comm (ω q) 2,
      pow_mul,show (8:ℝ)^2=64 by norm_num]
  have h' : x^2≤((8:ℝ)^(ω q)*Real.sqrt q*(max (q.gcd U) (q.gcd V):ℕ))^2 := by
    rw [hs]
    refine h.trans ?_
    let M : ℝ := ((max (q.gcd U) (q.gcd V) : ℕ) : ℝ)
    have hM : (q.gcd U:ℝ)*(q.gcd V:ℝ)≤M*M :=
      mul_le_mul (by dsimp only [M]; exact_mod_cast le_max_left (q.gcd U) (q.gcd V))
        (by dsimp only [M]; exact_mod_cast le_max_right (q.gcd U) (q.gcd V))
        (Nat.cast_nonneg _) (by dsimp only [M]; positivity)
    calc
      _ = ((64:ℝ)^(ω q)*q)*((q.gcd U:ℝ)*(q.gcd V:ℝ)) := by ring
      _ ≤ ((64:ℝ)^(ω q)*q)*(M*M) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by dsimp only [M]; ring
  exact (abs_le_of_sq_le_sq' h' (by positivity)).2

/-- The primitive quartic complete sum, reduced to local bounds at exponents at least two. -/
theorem norm_completeBalancedCorrelation_of_isolated_of_local {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a : Fin 4 → ℤ)
    (hi : ∃ i, isolated a i)
    (hPP : ∀ p k : ℕ, p.Prime → 2≤k → ∀ [NeZero (p^k)]
      (ξ : DirichletCharacter ℂ (p^k)), ξ.IsPrimitive →
      ∀ c : Fin 4 → ℤ, discriminantProduct c ≠ 0 →
        ‖completeBalancedCorrelation ξ c‖≤8*Real.sqrt (p^k:ℕ)*
          Real.sqrt ((p^k).gcd (discriminantProduct c).natAbs))
    (hShared : ∀ p k : ℕ, p.Prime → 2≤k → ∀ [NeZero (p^k)]
      (ξ : DirichletCharacter ℂ (p^k)), ξ.IsPrimitive →
      ∀ c : Fin 4 → ℤ, c 2=c 1 ∨ c 3=c 1 →
        ‖completeBalancedCorrelation ξ c‖≤2*Real.sqrt (p^k:ℕ)*
          ((p^k).gcd (leftoverDifference c).natAbs:ℕ)) :
    ∃ i, isolated a i ∧ ‖completeBalancedCorrelation χ a‖≤
      (8:ℝ)^(ω q)*Real.sqrt q*(q.gcd (rootDiffProduct a i)) := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨π,hπ,hNorm⟩ := exists_front_perm χ a i
  let c := a ∘ π
  have h0 : isolated c 0 := (isolated_comp_perm a π 0).mpr (hπ ▸ hi)
  have hFront (k : Fin 4) (hk : isolated c k)
      (h : ‖completeBalancedCorrelation χ c‖ ≤
        (8:ℝ)^(ω q)*Real.sqrt q*(q.gcd (rootDiffProduct c k))) :
      ∃ i, isolated a i ∧ ‖completeBalancedCorrelation χ a‖≤
        (8:ℝ)^(ω q)*Real.sqrt q*(q.gcd (rootDiffProduct a i)) := by
    refine ⟨π k,(isolated_comp_perm a π k).mp hk,?_⟩
    rw [←hNorm,←rootDiffProduct_comp_perm]
    exact h
  have hBase (j : Fin 4) {p Q : ℕ} (hQ : Q=p) (hp : p.Prime) [NeZero Q]
      (ξ : DirichletCharacter ℂ Q) (hξ : ξ.IsPrimitive) :
      ‖completeBalancedCorrelation ξ c‖^2 ≤
        64*(Q:ℝ)*(Q.gcd (rootDiffProduct c 0))*(Q.gcd (rootDiffProduct c j)) := by
    subst Q
    letI : Fact p.Prime := ⟨hp⟩
    exact norm_completeBalancedCorrelation_prime_sq_bound ξ hξ c 0 j
  by_cases h : c 2=c 1 ∨ c 3=c 1
  · apply hFront 0 h0
    have hSq := norm_completeBalancedCorrelation_sq_of_primePowers c
      (rootDiffProduct c 0) (rootDiffProduct c 0) q ?_ χ hχ
    · simpa only [max_self] using norm_le_of_sq_max_gcd hSq
    intro p k hp hk hz ξ hξ
    by_cases hk1 : k=1
    · exact hBase 0 (show p^k=p by simp [hk1]) hp ξ hξ
    · let Q := p^k
      let G := Q.gcd (rootDiffProduct c 0)
      have hG : Q.gcd (leftoverDifference c).natAbs ≤ G :=
        le_gcd_of_dvd_gcd (NeZero.pos Q) (leftoverDifference_dvd c h)
      have hpw := hShared p k hp (by omega) ξ hξ c h
      have hB : ‖completeBalancedCorrelation ξ c‖≤8*Real.sqrt Q*G := by
        refine hpw.trans ?_
        gcongr
        norm_num
      have hB' := pow_le_pow_left₀ (norm_nonneg _) hB 2
      rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hB'
      exact hB'.trans_eq (by ring)
  · have h1 : isolated c 1 := by
      intro j hj
      fin_cases j
      · exact (h0 1 (by decide)).symm
      · exact (hj rfl).elim
      · exact fun e => h (Or.inl e)
      · exact fun e => h (Or.inr e)
    have hD : discriminantProduct c≠0 := by
      unfold discriminantProduct
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (h0 2 (by decide)).symm) (sub_ne_zero.mpr (h0 3 (by decide)).symm))
        (sub_ne_zero.mpr (h1 2 (by decide)).symm)) (sub_ne_zero.mpr (h1 3 (by decide)).symm)
    have hSq := norm_completeBalancedCorrelation_sq_of_primePowers c
      (rootDiffProduct c 0) (rootDiffProduct c 1) q ?_ χ hχ
    · have hB := norm_le_of_sq_max_gcd hSq
      rcases le_total (q.gcd (rootDiffProduct c 0)) (q.gcd (rootDiffProduct c 1)) with hh|hh
      · rw [max_eq_right hh] at hB
        exact hFront 1 h1 hB
      · rw [max_eq_left hh] at hB
        exact hFront 0 h0 hB
    intro p k hp hk hz ξ hξ
    by_cases hk1 : k=1
    · exact hBase 1 (show p^k=p by simp [hk1]) hp ξ hξ
    · have hB := hPP p k hp (by omega) ξ hξ c hD
      have hh := norm_sq_le_of_sqrt_products (norm_nonneg _) hB
        (gcd_discriminantProduct_le (p^k) (NeZero.pos (p^k)) c)
      push_cast at hh
      exact hh.trans_eq (by push_cast; ring)

end
end GoldbachBurgess
end

-- Adapted from FixedModulusZeroClassSquare at revision 1dfedf0c4.

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

noncomputable section

variable {q : ℕ}

-- The square-zero shift argument also occurs in FareyHyperbolaRectangles.
private theorem zmod_isUnit_add_square_zero {q : ℕ} (u t : ZMod q) (ht : t ^ 2 = 0) :
    IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 2 = 0) : IsUnit (v + s) := by
    refine isUnit_iff_exists_inv.mpr ⟨v⁻¹ - s * v⁻¹ ^ 2, ?_⟩
    have hi := ZMod.mul_inv_of_unit v hv
    linear_combination (1 - s * v⁻¹) * hi - v⁻¹ ^ 2 * hs
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by simpa using ht)
  · intro hu
    exact step u t hu ht

def rationalValue (χ : DirichletCharacter ℂ q) (f g : (ZMod q)[X]) (x : ZMod q) : ℂ :=
  χ (f.eval x)*(χ⁻¹) (g.eval x)

def logarithmicSlope (f g : (ZMod q)[X]) (x : ZMod q) : ZMod q :=
  f.derivative.eval x*(f.eval x)⁻¹ - g.derivative.eval x*(g.eval x)⁻¹

private theorem mul_sq_eq_zero (a t : ZMod q) (ht : t^2=0) : (a*t)^2=0 := by
  rw [mul_pow,ht,mul_zero]

private theorem eval_add_eq_eval_mul (F : (ZMod q)[X]) {x t : ZMod q} (ht : t^2=0)
    (hu : IsUnit (F.eval x)) :
    F.eval (x+t) = F.eval x * (1+t*(F.derivative.eval x*(F.eval x)⁻¹)) := by
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ ht]
  have hi := ZMod.mul_inv_of_unit _ hu
  linear_combination (-t*F.derivative.eval x)*hi

private theorem invChar_one_add (χ : DirichletCharacter ℂ q) {s : ZMod q} (hs : s^2=0) :
    χ⁻¹ (1+s) = χ (1-s) := by
  rw [MulChar.inv_apply_eq_inv']
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul]
  have h : (1+s)*(1-s)=1 := by linear_combination -hs
  rw [h,map_one]

theorem rationalValue_sqzero_shift (χ : DirichletCharacter ℂ q) (f g : (ZMod q)[X])
    {x t : ZMod q} (ht : t^2=0) (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    rationalValue χ f g (x+t) = χ (1+t*logarithmicSlope f g x)*rationalValue χ f g x := by
  rw [rationalValue, eval_add_eq_eval_mul f ht hf, eval_add_eq_eval_mul g ht hg, map_mul, map_mul]
  have hs : (t*(g.derivative.eval x*(g.eval x)⁻¹))^2=0 := by
    rw [mul_comm t]
    exact mul_sq_eq_zero _ _ ht
  rw [invChar_one_add χ hs]
  have he : (1+t*(f.derivative.eval x*(f.eval x)⁻¹))*
      (1-t*(g.derivative.eval x*(g.eval x)⁻¹)) = 1+t*logarithmicSlope f g x := by
    unfold logarithmicSlope
    linear_combination -(f.derivative.eval x*(f.eval x)⁻¹)*(g.derivative.eval x*(g.eval x)⁻¹)*ht
  rw [←he,map_mul,rationalValue]
  ring

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open DirichletCharacter

theorem linear_pow_of_square_zero {R : Type*} [CommRing R] (t : R) (ht : t^2=0) (m : ℕ) :
    (1+t)^m = 1+t*(m:R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (m:R)*ht

private theorem pow_natCast_eq_zero_of_le {p r s : ℕ} (h : s≤r) :
    (((p^r:ℕ):ZMod (p^s)))=0 := by
  rw [← Nat.cast_zero,ZMod.natCast_eq_natCast_iff,Nat.modEq_zero_iff_dvd]
  exact Nat.pow_dvd_pow p h

private theorem top_layer_sqzero (p k : ℕ) (hk : 0<k) :
    ((((p^k:ℕ):ZMod (p^(k+1))))^2)=0 := by
  rw [←Nat.cast_pow,←pow_mul]
  exact pow_natCast_eq_zero_of_le (by omega : k+1≤k*2)

/-- A primitive character must be nontrivial on the generator of the
last square-zero principal-unit layer. -/
theorem primitive_last_layer_ne_one {p k : ℕ} (hp : p.Prime) (hk : 0<k)
    (χ : DirichletCharacter ℂ (p^(k+1))) (hχ : χ.IsPrimitive) :
    χ (1+((p^k:ℕ):ZMod (p^(k+1)))) ≠ 1 := by
  classical
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro h
  have hd : p^k∣p^(k+1) := Nat.pow_dvd_pow p (by omega)
  have H : χ.FactorsThrough (p^k) := by
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    have huc : (ZMod.unitsMap hd u : ZMod (p^k))=1 := by
      rw [MonoidHom.mem_ker] at hu
      rw [hu,Units.val_one]
    let n := (u:ZMod (p^(k+1))).val
    have hn : (n:ZMod (p^k))=1 := by
      rw [ZMod.unitsMap_val,←ZMod.natCast_zmod_val (u:ZMod (p^(k+1))),ZMod.cast_natCast hd] at huc
      exact huc
    have hpk : 1<p^k := Nat.one_lt_pow (Nat.ne_of_gt hk) hp.one_lt
    have hm := (ZMod.natCast_eq_natCast_iff' n 1 (p^k)).mp (by simpa only [Nat.cast_one] using hn)
    rw [Nat.mod_eq_of_lt hpk] at hm
    have he : n=1+p^k*(n/p^k) := by
      rw [←hm]
      exact (Nat.mod_add_div n (p^k)).symm
    have huv : (u:ZMod (p^(k+1))) = 1+(((p^k:ℕ):ZMod (p^(k+1))))*((n/p^k:ℕ):ZMod (p^(k+1))) := by
      calc
        _ = (n:ZMod (p^(k+1))) := (ZMod.natCast_zmod_val _).symm
        _ = _ := by
          simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using
            congrArg (fun v : ℕ => (v:ZMod (p^(k+1)))) he
    change χ.toUnitHom u=1
    apply Units.val_injective
    rw [MulChar.coe_toUnitHom,Units.val_one,huv,←linear_pow_of_square_zero _ (top_layer_sqzero p k hk),map_pow,h,one_pow]
  have hdiv := conductor_dvd_of_mem_conductorSet χ H
  rw [hχ] at hdiv
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by omega : k<k+1)))
    (Nat.le_of_dvd (pow_pos hp.pos _) hdiv)

/-- On a square-zero principal-unit layer of prime-power modulus, the
primitive character detects exactly whether the reduced slope is zero. -/
theorem primitive_sqzero_phase_eq_one_iff {p a b : ℕ} (hp : p.Prime) (hb : 0<b) (hab : b≤a)
    (χ : DirichletCharacter ℂ (p^(a+b))) (hχ : χ.IsPrimitive) (z : ZMod (p^(a+b))) :
    χ (1+(((p^a:ℕ):ZMod (p^(a+b))))*z)=1 ↔ p^b∣z.val := by
  classical
  let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (p^(a+b))
  let t : R := ((p^a:ℕ):R)
  have ht : t^2=0 := by
    dsimp only [R,t]
    rw [←Nat.cast_pow,←pow_mul]
    exact pow_natCast_eq_zero_of_le (by omega : a+b≤a*2)
  have hv : IsUnit ((1:R)+t) := (IsNilpotent.isUnit_one_add ⟨2,ht⟩)
  let u := hv.unit
  let e : ℂˣ := χ.toUnitHom u
  have hE (n : ℕ) : (↑(e^n):ℂ)=χ (1+t*(n:R)) := by
    rw [Units.val_pow_eq_pow_val,show (e:ℂ)=χ (1+t) by
      dsimp only [e,u]; rw [MulChar.coe_toUnitHom,hv.unit_spec],←map_pow,
      linear_pow_of_square_zero _ ht]
  have hPow : e^(p^b)=1 := by
    apply Units.val_injective
    rw [hE,Units.val_one]
    have hzero : t*((p^b:ℕ):R)=0 := by
      dsimp only [t,R]
      rw [←Nat.cast_mul,←pow_add,ZMod.natCast_self]
    rw [hzero,add_zero,map_one]
  have hNe : e^(p^(b-1))≠1 := by
    intro h
    let k := a+(b-1)
    have he : k+1=a+b := by dsimp only [k]; omega
    have hk : 0<k := by dsimp only [k]; omega
    have hh := primitive_last_layer_ne_one hp hk
    rw [he] at hh
    have hLast : χ (1+((p^k:ℕ):R))≠1 := hh χ hχ
    have hx := congrArg (fun z : ℂˣ => (z:ℂ)) h
    rw [hE,Units.val_one] at hx
    have ht' : t*((p^(b-1):ℕ):R)=((p^k:ℕ):R) := by
      dsimp only [t,k]
      rw [←Nat.cast_mul,←pow_add]
    rw [ht'] at hx
    exact hLast hx
  have hOrd : orderOf e = p^b := by
    obtain ⟨j,hj,hej⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hPow)
    by_cases h : j=b
    · simpa only [h] using hej
    · exact (hNe (orderOf_dvd_iff_pow_eq_one.mp (hej ▸ Nat.pow_dvd_pow p (by omega : j≤b-1)))).elim
  change χ (1+t*z)=1 ↔ p^b∣z.val
  conv_lhs => rw [←ZMod.natCast_zmod_val z,←hE]
  constructor
  · intro h
    rw [←hOrd]
    exact orderOf_dvd_of_pow_eq_one (Units.val_injective (by simpa only [Units.val_one] using h))
  · intro h
    have hpow := orderOf_dvd_iff_pow_eq_one.mp (show orderOf e∣z.val from hOrd.symm ▸ h)
    simpa only [Units.val_one] using congrArg (fun w : ℂˣ => (w:ℂ)) hpow

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset

private theorem zmod_finEquiv_natCast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = ((i:ℕ):ZMod n) := by
  apply ZMod.val_injective n
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- Mixed-radix expansion of a finite sum. `u` is the least residue and
`v` is the independent second digit, even when the moduli are not coprime. -/
theorem sum_zmod_digits {s t : ℕ} [NeZero (s*t)] {M : Type*} [AddCommMonoid M]
    (F : ZMod (s*t) → M) :
    (∑ x : ZMod (s*t), F x) =
      ∑ u : Fin t, ∑ v : Fin s, F (((u:ℕ):ZMod (s*t))+((t:ℕ):ZMod (s*t))*((v:ℕ):ZMod (s*t))) := by
  let e : Fin s × Fin t ≃ ZMod (s*t) :=
    finProdFinEquiv.trans (ZMod.finEquiv (s*t)).toEquiv
  calc
    _ = ∑ z : Fin s × Fin t, F (e z) := (Equiv.sum_comp e F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      change F (ZMod.finEquiv (s*t) (finProdFinEquiv (v,u))) = _
      rw [zmod_finEquiv_natCast,finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]

theorem sum_zmod_digits_of_eq {q s t : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (h : q=s*t) (F : ZMod q → M) :
    (∑ x : ZMod q, F x) =
      ∑ u : Fin t, ∑ v : Fin s, F (((u:ℕ):ZMod q)+((t:ℕ):ZMod q)*((v:ℕ):ZMod q)) := by
  subst q
  exact sum_zmod_digits F

theorem zmod_castHom_eq_zero_iff_dvd_val {m n : ℕ} [NeZero n] (h : m∣n) (z : ZMod n) :
    ZMod.castHom h (ZMod m) z=0 ↔ m∣z.val := by
  conv_lhs => rw [←ZMod.natCast_zmod_val z,map_natCast]
  exact ZMod.natCast_eq_zero_iff _ _

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

noncomputable section

private theorem geom_fin_of_pow_eq_one {w : ℂ} {n : ℕ} (hw : w^n=1) :
    (∑ j : Fin n,w^(j:ℕ)) = if w=1 then (n:ℂ) else 0 := by
  classical
  by_cases h : w=1
  · simp [h]
  · rw [ite_eq_right h,Fin.sum_univ_eq_sum_range]
    have he := geom_sum_mul w n
    rw [hw,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

/-- Square-zero block evaluation, retaining exact phase and primary residue.
This is the first stationary-phase identity in Burgess 1962, §2. -/
theorem sum_rationalValue_prime_power_digits {p a b : ℕ} (hp : p.Prime)
    (hb : 0<b) (hab : b≤a) (χ : DirichletCharacter ℂ (p^(a+b))) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p^(a+b)))[X]) :
    let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (∑ x : ZMod (p^(a+b)), rationalValue χ f g x) =
      ((p^b:ℕ):ℂ) * ∑ u : Fin (p^a),
        if IsUnit (f.eval ((u:ℕ):ZMod (p^(a+b)))) ∧
          IsUnit (g.eval ((u:ℕ):ZMod (p^(a+b)))) ∧
          p^b∣(logarithmicSlope f g ((u:ℕ):ZMod (p^(a+b)))).val
        then rationalValue χ f g ((u:ℕ):ZMod (p^(a+b))) else 0 := by
  classical
  let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let R := ZMod (p^(a+b))
  let t : R := ((p^a:ℕ):R)
  have ht : t^2=0 := by
    dsimp only [t,R]
    rw [←Nat.cast_pow,←pow_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow p (by omega)
  have htMul : t*((p^b:ℕ):R)=0 := by
    dsimp only [t,R]
    rw [←Nat.cast_mul,←pow_add,ZMod.natCast_self]
  have hq : p^(a+b) = (p^b)*(p^a) := by rw [pow_add,mul_comm]
  rw [sum_zmod_digits_of_eq hq,mul_sum]
  apply sum_congr rfl
  intro u _
  let x : R := ((u:ℕ):R)
  let S := logarithmicSlope f g x
  let w := χ (1+t*S)
  have hOne : w^(p^b)=1 := by
    dsimp only [w]
    rw [←map_pow χ,linear_pow_of_square_zero _ (by rw [mul_pow,ht,zero_mul]),
      mul_right_comm t,htMul,zero_mul,add_zero,map_one]
  have hPhase : w=1 ↔ p^b∣S.val := primitive_sqzero_phase_eq_one_iff hp hb hab χ hχ S
  change (∑ v : Fin (p^b), rationalValue χ f g (x+t*((v:ℕ):R))) =
    ((p^b:ℕ):ℂ)*(if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p^b∣S.val
      then rationalValue χ f g x else 0)
  by_cases h : IsUnit (f.eval x) ∧ IsUnit (g.eval x)
  · have hShift (v : Fin (p^b)) : rationalValue χ f g (x+t*((v:ℕ):R)) =
        w^(v:ℕ)*rationalValue χ f g x := by
      have hy : (t*((v:ℕ):R))^2=0 := by rw [mul_pow,ht,zero_mul]
      rw [rationalValue_sqzero_shift χ f g hy h.1 h.2,show (t*((v:ℕ):R))*logarithmicSlope f g x=
        (t*S)*((v:ℕ):R) by dsimp only [S]; ring]
      rw [←linear_pow_of_square_zero _ (by rw [mul_pow,ht,zero_mul]),map_pow]
    simp_rw [hShift,←sum_mul,geom_fin_of_pow_eq_one hOne,hPhase]
    by_cases hs : p^b∣S.val <;> simp [h.1,h.2,hs]
  · have h0 (v : Fin (p^b)) : rationalValue χ f g (x+t*((v:ℕ):R))=0 := by
      have hNu (F : R[X]) (hF : ¬IsUnit (F.eval x)) :
          ¬IsUnit (F.eval (x+t*((v:ℕ):R))) := by
        have hy : (t*((v:ℕ):R))^2=0 := by rw [mul_pow,ht,zero_mul]
        rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy,
          zmod_isUnit_add_square_zero _ _ (by rw [mul_pow,hy,mul_zero])]
        exact hF
      by_cases hf : IsUnit (f.eval x)
      · have hg := hNu g (fun hg => h ⟨hf,hg⟩)
        simp [rationalValue,MulChar.map_nonunit _ hg]
      · simp [rationalValue,MulChar.map_nonunit _ (hNu f hf)]
    have hn : ¬ (IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p^b∣S.val) :=
      fun hh => h ⟨hh.1,hh.2.1⟩
    simp [h0,hn]

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Polynomial

noncomputable section

section CommRing

variable {R : Type*} [CommRing R]

def splitQuadratic (a b : R) : R[X] := (X-C a)*(X-C b)

def criticalLeading (a b c d : R) : R := a+b-c-d

def criticalMiddle (a b c d : R) : R := c*d-a*b

def criticalConstant (a b c d : R) : R := a*b*(c+d) - c*d*(a+b)

def criticalWronskian (f g : R[X]) : R[X] := f.derivative*g - g.derivative*f

theorem splitQuadratic_wronskian (a b c d : R) :
    criticalWronskian (splitQuadratic a b) (splitQuadratic c d) =
      C (criticalLeading a b c d)*X^2 + C (2*criticalMiddle a b c d)*X + C (criticalConstant a b c d) := by
  simp only [criticalWronskian,splitQuadratic,derivative_mul,derivative_X,derivative_C,
    sub_zero,one_mul,mul_one,criticalLeading,criticalMiddle,criticalConstant,map_add,map_sub,map_mul,map_ofNat]
  ring

theorem splitQuadratic_wronskian_eval (x a b c d : R) :
    (criticalWronskian (splitQuadratic a b) (splitQuadratic c d)).eval x =
      criticalLeading a b c d*x^2 + 2*criticalMiddle a b c d*x + criticalConstant a b c d := by
  rw [splitQuadratic_wronskian]
  simp

theorem criticalConstant_eq (a b c d : R) :
    criticalConstant a b c d =
      -criticalLeading a b c d*(a*b)-criticalMiddle a b c d*(a+b) := by
  unfold criticalConstant criticalLeading criticalMiddle
  ring

theorem critical_discriminant_eq (a b c d : R) :
    (criticalMiddle a b c d)^2-criticalLeading a b c d*criticalConstant a b c d =
      (a-c)*(a-d)*(b-c)*(b-d) := by
  unfold criticalMiddle criticalLeading criticalConstant
  ring

end CommRing
end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

/-- A congruence to precision strictly above the valuation preserves that
valuation. The nonzero condition is forced for the other representative. -/
theorem valuation_eq_of_pow_dvd_sub {p n : ℕ} [Fact p.Prime] {x y : ℤ}
    (hy : y≠0) (hyn : padicValInt p y<n) (hxy : (p:ℤ)^n∣x-y) :
    x≠0 ∧ padicValInt p x=padicValInt p y := by
  let d := padicValInt p y
  have hx : x≠0 := by
    intro hz
    rw [hz,zero_sub,dvd_neg,padicValInt_dvd_iff] at hxy
    rcases hxy with h|h
    · exact hy h
    · omega
  have hPow (r : ℕ) (hr : r≤n) : (p:ℤ)^r∣x-y :=
    (pow_dvd_pow _ hr).trans hxy
  have hLow : d≤padicValInt p x := by
    have he := dvd_add (hPow d hyn.le) (padicValInt_dvd (p:=p) y)
    rw [sub_add_cancel,padicValInt_dvd_iff] at he
    exact he.resolve_left hx
  have hHigh : padicValInt p x≤d := by
    by_contra! h
    have hD : (p:ℤ)^(d+1)∣y := by
      have hx' : (p:ℤ)^(d+1)∣x := (padicValInt_dvd_iff _ _).mpr (Or.inr h)
      simpa only [sub_sub_cancel] using dvd_sub hx' (hPow (d+1) (by omega))
    rw [padicValInt_dvd_iff] at hD
    exact (Nat.not_succ_le_self d) (hD.resolve_left hy)
  exact ⟨hx,le_antisymm hHigh hLow⟩

private theorem pow_dvd_of_sq_congruence_zero {p n : ℕ} [Fact p.Prime] {x : ℤ}
    (h : (p:ℤ)^n∣x^2) : (p:ℤ)^((n+1)/2)∣x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [pow_two,padicValInt_dvd_iff,padicValInt.mul hx hx] at h
    have hn := h.resolve_left (mul_ne_zero hx hx)
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

/-- Two square roots modulo a prime power have the same or opposite sign
up to the exact loss allowed by the valuation of their nonzero target. -/
theorem sqroot_two_classes {p n : ℕ} [Fact p.Prime] {D x y : ℤ} (hD : D≠0)
    (hx : (p:ℤ)^n∣x^2-D) (hy : (p:ℤ)^n∣y^2-D) :
    let loss := (padicValInt p D)/2+padicValInt p (2:ℤ)
    (p:ℤ)^(n-loss)∣x-y ∨ (p:ℤ)^(n-loss)∣x+y := by
  dsimp only
  let d := padicValInt p D
  let e := padicValInt p (2:ℤ)
  by_cases hdn : n≤d
  · have hD' : (p:ℤ)^n∣D := (padicValInt_dvd_iff _ _).mpr (Or.inr hdn)
    have hSq (z : ℤ) (hz : (p:ℤ)^n∣z^2-D) : (p:ℤ)^((n+1)/2)∣z := by
      apply pow_dvd_of_sq_congruence_zero
      simpa only [sub_add_cancel] using dvd_add hz hD'
    exact Or.inl ((pow_dvd_pow _ (by omega : n-(d/2+e)≤(n+1)/2)).trans
      (dvd_sub (hSq x hx) (hSq y hy)))
  · have hd : d<n := lt_of_not_ge hdn
    obtain ⟨hy2,hyv⟩ := valuation_eq_of_pow_dvd_sub hD hd hy
    have hy0 : y≠0 := fun h => hy2 (by simp [h])
    rw [pow_two,padicValInt.mul hy0 hy0] at hyv
    have hY : padicValInt p (2*y) = d/2+e := by
      rw [padicValInt.mul (by decide : (2:ℤ)≠0) hy0]
      omega
    by_cases hA : x-y=0
    · simp [hA]
    by_cases hB : x+y=0
    · simp [hB]
    have hProd : (p:ℤ)^n∣(x-y)*(x+y) := by
      convert dvd_sub hx hy using 1
      ring
    have hProd' : n≤padicValInt p (x-y)+padicValInt p (x+y) := by
      rw [padicValInt_dvd_iff,padicValInt.mul hA hB] at hProd
      exact hProd.resolve_left (mul_ne_zero hA hB)
    have hs : padicValInt p (x-y)≤d/2+e ∨ padicValInt p (x+y)≤d/2+e := by
      by_contra! h
      have ha : (p:ℤ)^(d/2+e+1)∣x-y := (padicValInt_dvd_iff _ _).mpr (Or.inr h.1)
      have hb : (p:ℤ)^(d/2+e+1)∣x+y := (padicValInt_dvd_iff _ _).mpr (Or.inr h.2)
      have hc : (p:ℤ)^(d/2+e+1)∣2*y := by
        convert dvd_sub hb ha using 1
        ring
      rw [padicValInt_dvd_iff,hY] at hc
      exact (Nat.not_succ_le_self _) (hc.resolve_left (mul_ne_zero (by decide) hy0))
    rcases hs with ha|hb
    · exact Or.inr ((padicValInt_dvd_iff _ _).mpr (Or.inr (by omega)))
    · exact Or.inl ((padicValInt_dvd_iff _ _).mpr (Or.inr (by omega)))

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset
open scoped Classical

/-- Cancel the nonzero coefficient in a prime-power divisibility bound. -/
theorem pow_dvd_cancel_left_valuation {p n : ℕ} [Fact p.Prime] {x y : ℤ} (hx : x≠0)
    (h : (p:ℤ)^n∣x*y) : (p:ℤ)^(n-padicValInt p x)∣y := by
  by_cases hy : y=0
  · simp [hy]
  · rw [padicValInt_dvd_iff,padicValInt.mul hx hy] at h
    have hi := h.resolve_left (mul_ne_zero hx hy)
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

private theorem card_residue_class_subset_le {p k loss : ℕ} (hp : 0<p) (S : Finset ℕ)
    (hS : S⊆range (p^k))
    (hcongr : ∀ x∈S,∀ y∈S,(p:ℤ)^(k-loss)∣(y:ℤ)-x) :
    S.card≤p^(min k loss) := by
  classical
  let m := p^(k-loss)
  let n := p^(min k loss)
  have hm : 0 < m := pow_pos hp _
  have he : n*m=p^k := by
    dsimp only [n,m]
    rw [←pow_add,show min k loss+(k-loss)=k by omega]
  have hm' : (m:ℤ)=(p:ℤ)^(k-loss) := by simp [m]
  have hMaps : (S:Set ℕ).MapsTo (fun x=>x/m) (range n : Finset ℕ) := by
    intro x hx
    have hx' : x<n*m := by rw [he]; exact mem_range.mp (hS hx)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr hx')
  have hInj : (S:Set ℕ).InjOn (fun x=>x/m) := by
    intro x hx y hy h
    have hh := hcongr x hx y hy
    rw [←hm',←Int.modEq_iff_dvd] at hh
    have hmod : Nat.mod x m = Nat.mod y m := Int.natCast_modEq_iff.mp hh
    have hx' := Nat.mod_add_div x m
    have hy' := Nat.mod_add_div y m
    change Nat.mod x m + m * (x / m) = x at hx'
    change Nat.mod y m + m * (y / m) = y at hy'
    change x/m=y/m at h
    rw [hmod,h] at hx'
    exact hx'.symm.trans hy'
  simpa only [card_range,n] using card_le_card_of_injOn _ hMaps hInj

private theorem root_linear_case_charge {p k : ℕ} [Fact p.Prime] {L M N s u x : ℤ}
    (hN : N = -L*u-M*s) (hD : M^2-L*N≠0)
    (hL : (p:ℤ)^k∣L) (hr : (p:ℤ)^k∣L*x^2+2*M*x+N) :
    (p:ℤ)^(k-padicValInt p (M^2-L*N)/2)∣2*x-s := by
  let z := 2*x-s
  have hm : (p:ℤ)^k∣M*z := by
    have h := dvd_sub hr (dvd_mul_of_dvd_left hL (x^2-u))
    convert h using 1
    dsimp only [z]
    linear_combination -hN
  have hn : (p:ℤ)^k∣N*z := by
    have h := dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hL (u*z)))
      (dvd_mul_of_dvd_right hm s)
    convert h using 1
    linear_combination z*hN
  have hp₁ : (p:ℤ)^(k+k)∣(M*z)^2 := by
    rw [pow_add,pow_two]
    exact mul_dvd_mul hm hm
  have hp₂ : (p:ℤ)^(k+k)∣L*(N*z)*z := by
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hL hn) z
  have h : (p:ℤ)^(k+k)∣(M^2-L*N)*z^2 := by
    convert dvd_sub hp₁ hp₂ using 1
    ring
  by_cases hz : z=0
  · simp [show 2*x-s=0 from hz]
  · have h' : (p:ℤ)^(k+k)∣(M^2-L*N)*(z*z) := by simpa only [pow_two] using h
    rw [padicValInt_dvd_iff,padicValInt.mul hD (mul_ne_zero hz hz),padicValInt.mul hz hz] at h'
    have h2 := h'.resolve_left (mul_ne_zero hD (mul_ne_zero hz hz))
    change (p:ℤ)^(k-padicValInt p (M^2-L*N)/2)∣z
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

/-- The critical congruence for a balanced split quartic has at most two
root classes after the loss from its quadratic discriminant. This is the
finite count in Burgess 1962, Lemma 5, with the two-adic cost explicit. -/
theorem quadratic_critical_roots_card_le {p k : ℕ} [Fact p.Prime] {L M N s u : ℤ}
    (hN : N = -L*u-M*s) (hD : M^2-L*N≠0) :
    let loss := padicValInt p (M^2-L*N)/2+padicValInt p (2:ℤ)
    (((range (p^k)).filter (fun x : ℕ => (p:ℤ)^k∣L*(x:ℤ)^2+2*M*x+N)).card) ≤
      2*p^(min k loss) := by
  classical
  let S := (range (p^k)).filter (fun x : ℕ => (p:ℤ)^k∣L*(x:ℤ)^2+2*M*x+N)
  let D := M^2-L*N
  let v := padicValInt p D/2
  let loss := v+padicValInt p (2:ℤ)
  change S.card ≤ 2*p^(min k loss)
  have hp := (Fact.out : p.Prime).pos
  by_cases hL : (p:ℤ)^k∣L
  · have hcongr (x : ℕ) (hx : x∈S) : (p:ℤ)^(k-v)∣2*(x:ℤ)-s :=
      root_linear_case_charge hN hD hL (mem_filter.mp hx).2
    have h (x : ℕ) (hx : x∈S) (y : ℕ) (hy : y∈S) : (p:ℤ)^(k-loss)∣(y:ℤ)-x := by
      have he : (p:ℤ)^(k-v)∣2*((y:ℤ)-x) := by
        convert dvd_sub (hcongr y hy) (hcongr x hx) using 1
        ring
      have h := pow_dvd_cancel_left_valuation (by decide : (2:ℤ)≠0) he
      simpa only [loss,Nat.sub_sub] using h
    have hle := card_residue_class_subset_le hp S (filter_subset ..) h
    omega
  · by_cases hS : S.Nonempty
    · obtain ⟨x₀,hx₀⟩ := hS
      let ℓ := padicValInt p L
      have hL0 : L≠0 := fun h => hL (h ▸ dvd_zero _)
      let Y (x : ℕ) := L*(x:ℤ)+M
      have hsq (x : ℕ) (hx : x∈S) : (p:ℤ)^(k+ℓ)∣(Y x)^2-D := by
        have hd := mul_dvd_mul (mem_filter.mp hx).2 (padicValInt_dvd (p:=p) L)
        rw [←pow_add] at hd
        convert hd using 1
        dsimp only [Y,D]
        ring
      let A := S.filter (fun x => (p:ℤ)^(k+ℓ-loss)∣Y x-Y x₀)
      let B := S.filter (fun x => (p:ℤ)^(k+ℓ-loss)∣Y x+Y x₀)
      have hSub : S⊆A∪B := by
        intro x hx
        have hC := sqroot_two_classes hD (hsq x hx) (hsq x₀ hx₀)
        rcases hC with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
      have hDiff (x y : ℕ) (hh : (p:ℤ)^(k+ℓ-loss)∣Y y-Y x) : (p:ℤ)^(k-loss)∣(y:ℤ)-x := by
        have he : Y y-Y x=L*((y:ℤ)-x) := by dsimp only [Y]; ring
        rw [he] at hh
        have h := pow_dvd_cancel_left_valuation hL0 hh
        have hh : k+ℓ-loss-padicValInt p L=k-loss := by dsimp only [ℓ]; omega
        rwa [hh] at h
      have hA := card_residue_class_subset_le hp A ((filter_subset ..).trans (filter_subset ..))
        (fun x hx y hy => hDiff x y (by
          convert dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2 using 1
          ring))
      have hB := card_residue_class_subset_le hp B ((filter_subset ..).trans (filter_subset ..))
        (fun x hx y hy => hDiff x y (by
          convert dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2 using 1
          ring))
      have hc := card_union_le A B
      have hle := card_le_card hSub
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
      exact Nat.zero_le _

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial GoldbachBurgess
open scoped Classical ComplexConjugate

noncomputable section

theorem completeBalancedCorrelation_eq_sum_rationalValue {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : Fin 4 → ℤ) :
    completeBalancedCorrelation χ a = ∑ x : ZMod q, rationalValue χ
      (splitQuadratic (a 0:ZMod q) (a 1:ZMod q))
      (splitQuadratic (a 2:ZMod q) (a 3:ZMod q)) x := by
  unfold completeBalancedCorrelation
  apply sum_congr rfl
  intro x _
  have hs (z : ZMod q) : starRingEnd ℂ (χ z) = (χ⁻¹) z := MulChar.star_apply' χ z
  simp [Fin.prod_univ_succ,balancedTerm,rationalValue,splitQuadratic,hs,mul_assoc]

theorem slope_mul_eval_eq_critical {q : ℕ} (f g : (ZMod q)[X]) {x : ZMod q}
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    logarithmicSlope f g x*f.eval x*g.eval x = (criticalWronskian f g).eval x := by
  have hf' := ZMod.mul_inv_of_unit _ hf
  have hg' := ZMod.mul_inv_of_unit _ hg
  simp only [logarithmicSlope,criticalWronskian,Polynomial.eval_sub,Polynomial.eval_mul]
  linear_combination f.derivative.eval x*g.eval x*hf' - g.derivative.eval x*f.eval x*hg'

def criticalIntEval (c : Fin 4 → ℤ) (x : ℤ) : ℤ :=
  criticalLeading (c 0) (c 1) (c 2) (c 3)*x^2+
    2*criticalMiddle (c 0) (c 1) (c 2) (c 3)*x+
      criticalConstant (c 0) (c 1) (c 2) (c 3)

def criticalCount (p a b : ℕ) (c : Fin 4 → ℤ) : ℕ :=
  ((range (p^a)).filter (fun n : ℕ => (p:ℤ)^b∣criticalIntEval c n)).card

theorem criticalDvd_iff_phase_support {p q b : ℕ} [NeZero q] (hdiv : p^b∣q)
    (c : Fin 4 → ℤ) (n : ℕ) :
    let R := ZMod q; let x : R := (n:R)
    let f := splitQuadratic (c 0:R) (c 1:R)
    let g := splitQuadratic (c 2:R) (c 3:R)
    IsUnit (f.eval x) → IsUnit (g.eval x) →
    (((p:ℤ)^b∣criticalIntEval c n) ↔ p^b∣(logarithmicSlope f g x).val) := by
  dsimp only
  intro hF hG
  let E := ZMod.castHom hdiv (ZMod (p^b))
  let F := splitQuadratic (c 0:ZMod q) (c 1:ZMod q)
  let G := splitQuadratic (c 2:ZMod q) (c 3:ZMod q)
  let x : ZMod q := (n:ZMod q)
  let S := logarithmicSlope F G x
  have hw := congrArg E (slope_mul_eval_eq_critical F G hF hG)
  change E (S*F.eval x*G.eval x)=E ((criticalWronskian F G).eval x) at hw
  rw [map_mul,map_mul] at hw
  have hc : E ((criticalWronskian F G).eval x) = (criticalIntEval c n : ZMod (p^b)) := by
    simp [F,G,x,criticalIntEval,splitQuadratic_wronskian_eval,criticalLeading,criticalMiddle,criticalConstant,
      map_add,map_mul,map_sub,map_pow,map_ofNat]
  rw [hc] at hw
  change (p:ℤ)^b∣criticalIntEval c n ↔ p^b∣S.val
  rw [←Int.natCast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,←hw,
    ←(zmod_castHom_eq_zero_iff_dvd_val hdiv S),mul_assoc]
  change E S*(E (F.eval x)*E (G.eval x))=0 ↔ E S=0
  constructor
  · intro hz
    apply (hF.map E |>.mul (hG.map E)).mul_left_inj.mp
    simpa only [zero_mul] using hz
  · intro hz
    rw [hz,zero_mul]
/-- Retain the explicit critical-residue count after the first stationary
phase. For `a=b` this is the complete even-power estimate. -/
theorem norm_balanced_prime_power_le_criticalCount {p a b : ℕ} (hp : p.Prime)
    (hb : 0<b) (hab : b≤a) (χ : DirichletCharacter ℂ (p^(a+b))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) :
    let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ‖completeBalancedCorrelation χ c‖≤((p^b:ℕ):ℝ)*criticalCount p a b c := by
  classical
  let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  rw [completeBalancedCorrelation_eq_sum_rationalValue,
    sum_rationalValue_prime_power_digits hp hb hab χ hχ,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u : Fin (p^a), (if (p:ℤ)^b∣criticalIntEval c (u:ℕ) then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro u _
      split
      · rename_i h
        rw [ite_eq_left ((criticalDvd_iff_phase_support (Nat.pow_dvd_pow p (by omega : b≤a+b)) c u h.1 h.2.1).mpr h.2.2),rationalValue,norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using (χ⁻¹).norm_le_one _)
      · split <;> simp
    _ = _ := by
      calc
        _ = ∑ u ∈ range (p^a), if (p:ℤ)^b∣criticalIntEval c u then (1:ℝ) else 0 :=
          Fin.sum_univ_eq_sum_range (fun u : ℕ => if (p:ℤ)^b∣criticalIntEval c u then (1:ℝ) else 0) _
        _ = _ := by rw [←sum_filter]; simp [criticalCount]

/-- Burgess's even prime-power complete bound using the discriminant budget. -/
theorem norm_balanced_even_prime_power_discriminant {p k : ℕ} [Fact p.Prime]
    (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ)
    (hD : (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)≠0) :
    let _ : NeZero (p^(k+k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let loss := padicValInt p ((c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3))/2+padicValInt p (2:ℤ)
    ‖completeBalancedCorrelation χ c‖≤2*(p:ℝ)^k*(p:ℝ)^(min k loss) := by
  let hp : p.Prime := Fact.out
  let _ : NeZero (p^(k+k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  have h := quadratic_critical_roots_card_le (p:=p) (k:=k)
    (criticalConstant_eq (c 0) (c 1) (c 2) (c 3))
    (by rwa [critical_discriminant_eq])
  dsimp only at h
  rw [critical_discriminant_eq] at h
  have hr := norm_balanced_prime_power_le_criticalCount hp hk le_rfl χ hχ c
  refine hr.trans ?_
  have h' := mul_le_mul_of_nonneg_left
    (show (criticalCount p k k c:ℝ) ≤ 2*(p:ℝ)^
      (min k (padicValInt p ((c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3))/2+padicValInt p (2:ℤ))) by
      exact_mod_cast h) (by positivity : 0≤(p:ℝ)^k)
  push_cast at *
  nlinarith only [h']

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset
open scoped Classical

theorem sum_fin_digits_of_eq {q s t : ℕ} {M : Type*} [AddCommMonoid M]
    (h : q=s*t) (F : ℕ → M) :
    (∑ u : Fin q, F u.val) =
      ∑ u : Fin t, ∑ v : Fin s, F (u.val+t*v.val) := by
  let e : Fin s × Fin t ≃ Fin q := finProdFinEquiv.trans (finCongr h.symm)
  calc
    _ = ∑ z : Fin s × Fin t, F (e z).val := (Equiv.sum_comp e (fun j => F (j:ℕ))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      simp [e,finProdFinEquiv_apply_val]

theorem card_filter_range_eq_sum_fin {q : ℕ} (P : ℕ→Prop) :
    (((range q).filter P).card:ℝ)=∑ u : Fin q, if P u.val then (1:ℝ) else 0 := by
  calc
    _ = ∑ u ∈ range q, if P u then (1:ℝ) else 0 := by rw [←sum_filter]; simp
    _ = _ := (Fin.sum_univ_eq_sum_range (fun u : ℕ => if P u then (1:ℝ) else 0) q).symm

theorem quadratic_integer_lift {L M N x t v : ℤ} :
    L*(x+t*v)^2+2*M*(x+t*v)+N =
      (L*x^2+2*M*x+N)+(t*v)*(2*L*x+2*M)+L*(t*v)^2 := by ring

theorem quadratic_critical_lift_iff (p k j u v : ℕ) (hj : j≤k) (L M N : ℤ) :
    let P := fun x : ℤ => L*x^2+2*M*x+N
    (p:ℤ)^j∣P (u+p^k*v) ↔ (p:ℤ)^j∣P u := by
  dsimp only
  have h : ((p:ℤ)^j)∣(p:ℤ)^k*(v:ℤ) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
  rw [quadratic_integer_lift]
  rw [dvd_add_left (show ((p:ℤ)^j)∣L*((p:ℤ)^k*(v:ℤ))^2 from
    dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide : 2≠0))) L),
    dvd_add_left (dvd_mul_of_dvd_left h (2*L*(u:ℤ)+2*M))]

theorem quadratic_critical_singular_lift (p k u v : ℕ) (hk : 0<k) (L M N : ℤ)
    (h₀ : (p:ℤ)^(k+1)∣L*(u:ℤ)^2+2*M*(u:ℤ)+N)
    (h₁ : (p:ℤ)∣2*L*(u:ℤ)+2*M) :
    (p:ℤ)^(k+1)∣L*((u:ℤ)+(p:ℤ)^k*(v:ℤ))^2+2*M*((u:ℤ)+(p:ℤ)^k*(v:ℤ))+N := by
  rw [quadratic_integer_lift]
  have hA : (p:ℤ)^(k+1)∣((p:ℤ)^k*(v:ℤ))*(2*L*(u:ℤ)+2*M) := by
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_right _ _) h₁
  have hB : (p:ℤ)^(k+1)∣L*((p:ℤ)^k*(v:ℤ))^2 := by
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  exact dvd_add (dvd_add h₀ hA) hB

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial GoldbachBurgess
open scoped Classical

noncomputable section

def balancedF (q : ℕ) (c : Fin 4 → ℤ) : (ZMod q)[X] :=
  splitQuadratic (c 0:ZMod q) (c 1:ZMod q)

def balancedG (q : ℕ) (c : Fin 4 → ℤ) : (ZMod q)[X] :=
  splitQuadratic (c 2:ZMod q) (c 3:ZMod q)

def balancedUnitSupport (q : ℕ) (c : Fin 4 → ℤ) (n : ℕ) : Prop :=
  IsUnit ((balancedF q c).eval (n:ZMod q)) ∧ IsUnit ((balancedG q c).eval (n:ZMod q))

def supportedCritical (p q b : ℕ) (c : Fin 4 → ℤ) (n : ℕ) : Prop :=
  balancedUnitSupport q c n ∧ (p:ℤ)^b∣criticalIntEval c n

def supportedCriticalCount (p q a b : ℕ) (c : Fin 4 → ℤ) : ℕ :=
  ((range (p^a)).filter (supportedCritical p q b c)).card

def supportedRationalValue {p q : ℕ} (χ : DirichletCharacter ℂ q) (c : Fin 4 → ℤ)
    (b n : ℕ) : ℂ :=
  if supportedCritical p q b c n then
    rationalValue χ (balancedF q c) (balancedG q c) (n:ZMod q) else 0

theorem sum_balanced_eq_supported_stationary {p a b : ℕ} (hp : p.Prime)
    (hb : 0<b) (hab : b≤a) (χ : DirichletCharacter ℂ (p^(a+b))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) :
    let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    completeBalancedCorrelation χ c =
      ((p^b:ℕ):ℂ)*∑ u : Fin (p^a), supportedRationalValue (p:=p) χ c b u.val := by
  classical
  let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  rw [completeBalancedCorrelation_eq_sum_rationalValue,sum_rationalValue_prime_power_digits hp hb hab χ hχ]
  congr 1
  apply sum_congr rfl
  intro u _
  let q := p^(a+b)
  let n := u.val
  have he : (IsUnit ((balancedF q c).eval (n:ZMod q)) ∧
      IsUnit ((balancedG q c).eval (n:ZMod q)) ∧
      p^b∣(logarithmicSlope (balancedF q c) (balancedG q c) (n:ZMod q)).val) ↔
        supportedCritical p q b c n := by
    change _ ↔ balancedUnitSupport q c n ∧ _
    constructor
    · intro ⟨hF,hG,h⟩
      exact ⟨⟨hF,hG⟩,(criticalDvd_iff_phase_support (Nat.pow_dvd_pow p (by omega : b≤a+b)) c n hF hG).mpr h⟩
    · intro ⟨⟨hF,hG⟩,h⟩
      exact ⟨hF,hG,(criticalDvd_iff_phase_support (Nat.pow_dvd_pow p (by omega : b≤a+b)) c n hF hG).mp h⟩
  unfold supportedRationalValue
  exact if_congr he rfl rfl

theorem norm_rationalValue_le_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : (ZMod q)[X]) (x : ZMod q) : ‖rationalValue χ f g x‖≤1 := by
  rw [rationalValue,norm_mul]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
    (by simpa only [one_mul] using (χ⁻¹).norm_le_one _)

theorem norm_balanced_prime_power_le_supportedCriticalCount {p a b : ℕ} (hp : p.Prime)
    (hb : 0<b) (hab : b≤a) (χ : DirichletCharacter ℂ (p^(a+b))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) :
    let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ‖completeBalancedCorrelation χ c‖≤((p^b:ℕ):ℝ)*supportedCriticalCount p (p^(a+b)) a b c := by
  classical
  let _ : NeZero (p^(a+b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  rw [sum_balanced_eq_supported_stationary hp hb hab χ hχ c,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  rw [supportedCriticalCount,card_filter_range_eq_sum_fin]
  apply sum_le_sum
  intro u _
  unfold supportedRationalValue
  split
  · exact norm_rationalValue_le_one _ _ _ _
  · simp

theorem supportedCriticalCount_le_criticalCount (p q a b : ℕ) (c : Fin 4 → ℤ) :
    supportedCriticalCount p q a b c ≤ criticalCount p a b c := by
  classical
  apply card_le_card
  intro u hu
  have h := mem_filter.mp hu
  exact mem_filter.mpr ⟨h.1,h.2.2⟩

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Polynomial

noncomputable section

theorem splitQuadratic_eval_two {R : Type*} [CommRing R] (a b x y : R) :
    (splitQuadratic a b).eval (x+y) =
      (splitQuadratic a b).eval x + y*(splitQuadratic a b).derivative.eval x+y^2 := by
  simp only [splitQuadratic,eval_mul,eval_sub,eval_X,eval_C,derivative_mul,derivative_sub,
    derivative_X,derivative_C,sub_zero,one_mul,mul_one,eval_add]
  ring

theorem isUnit_splitQuadratic_eval_add_iff {R : Type*} [CommRing R] (a b x : R)
    {y : R} (h : IsNilpotent y) :
    IsUnit ((splitQuadratic a b).eval (x+y)) ↔ IsUnit ((splitQuadratic a b).eval x) := by
  have he (u : R) : IsUnit (u+y) ↔ IsUnit u := by
    constructor
    · intro hu
      simpa only [add_neg_cancel_right] using
        h.neg.isUnit_add_left_of_commute hu (Commute.all _ _)
    · exact fun hu => h.isUnit_add_left_of_commute hu (Commute.all _ _)
  have hm (u v : R) : IsUnit (u*v) ↔ IsUnit u ∧ IsUnit v := (Commute.all u v).isUnit_mul_iff
  simp only [splitQuadratic,eval_mul,eval_sub,eval_X,eval_C,hm]
  rw [show x+y-a=(x-a)+y by ring,show x+y-b=(x-b)+y by ring,he,he]

def quadraticSlopeCoeff {q : ℕ} (f g : (ZMod q)[X]) (x : ZMod q) : ZMod q :=
  (f.eval x)⁻¹ - (g.eval x)⁻¹ -
    (g.derivative.eval x*(g.eval x)⁻¹)*logarithmicSlope f g x

/-- Third-order truncation of the balanced rational phase for split quadratics. -/
theorem rationalValue_cubic_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b c d : ZMod q) {x y : ZMod q} (hy : y^3=0)
    (hF : IsUnit ((splitQuadratic a b).eval x))
    (hG : IsUnit ((splitQuadratic c d).eval x)) :
    let f := splitQuadratic a b
    let g := splitQuadratic c d
    rationalValue χ f g (x+y) =
      χ (1+y*logarithmicSlope f g x+y^2*quadraticSlopeCoeff f g x)*rationalValue χ f g x := by
  dsimp only
  let f := splitQuadratic a b
  let g := splitQuadratic c d
  let u := f.derivative.eval x*(f.eval x)⁻¹
  let v := (f.eval x)⁻¹
  let s := g.derivative.eval x*(g.eval x)⁻¹
  let t := (g.eval x)⁻¹
  have hX (a b : ZMod q) (hu : IsUnit ((splitQuadratic a b).eval x)) :
      let F := splitQuadratic a b
      F.eval (x+y)=F.eval x*(1+y*(F.derivative.eval x*(F.eval x)⁻¹)+y^2*(F.eval x)⁻¹) := by
    dsimp only
    rw [splitQuadratic_eval_two]
    have h' := ZMod.mul_inv_of_unit _ hu
    linear_combination -(y*(splitQuadratic a b).derivative.eval x+y^2)*h'
  have hY : (1+y*s+y^2*t)*(1-y*s+y^2*(s^2-t))=1 := by
    linear_combination (s^3-2*s*t+y*(s^2*t-t^2))*hy
  have hInv : (χ⁻¹) (1+y*s+y^2*t)=χ (1-y*s+y^2*(s^2-t)) := by
    rw [MulChar.inv_apply_eq_inv']
    apply inv_eq_of_mul_eq_one_right
    rw [←map_mul,hY,map_one]
  have hMain : (1+y*u+y^2*v)*(1-y*s+y^2*(s^2-t)) =
      1+y*(u-s)+y^2*(v-t-s*(u-s)) := by
    linear_combination (u*(s^2-t)-v*s+y*v*(s^2-t))*hy
  change rationalValue χ f g (x+y) =
    χ (1+y*(u-s)+y^2*(v-t-s*(u-s)))*rationalValue χ f g x
  unfold rationalValue
  rw [hX a b hF,hX c d hG]
  change χ (f.eval x*(1+y*u+y^2*v))*(χ⁻¹) (g.eval x*(1+y*s+y^2*t))=_
  rw [map_mul,map_mul,hInv,←hMain,map_mul]
  ring

theorem quadraticSlopeCoeff_mul_eval_eq {q : ℕ} (f g : (ZMod q)[X]) {x : ZMod q}
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    quadraticSlopeCoeff f g x*f.eval x*g.eval x =
      g.eval x-f.eval x-g.derivative.eval x*f.eval x*logarithmicSlope f g x := by
  have hf' := ZMod.mul_inv_of_unit _ hf
  have hg' := ZMod.mul_inv_of_unit _ hg
  unfold quadraticSlopeCoeff
  linear_combination g.eval x*hf' -
    (f.eval x+g.derivative.eval x*f.eval x*logarithmicSlope f g x)*hg'

end
end GoldbachBurgessPrimePower
end
