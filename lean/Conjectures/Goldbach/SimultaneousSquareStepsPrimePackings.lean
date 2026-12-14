import Mathlib
import Conjectures.Goldbach.BloomMaynard2022SarkozyNoSquareDifferences

open Finset Filter

namespace Conjectures.Goldbach.SimultaneousSquareStepsPrimePackings_aux

abbrev Triple := ℕ × ℕ × ℕ

def finish (z : Triple) := z.2.1 + z.1 * z.2.2 ^ 2

def pts (n : ℕ) (z : Triple) : Finset ℕ :=
  {z.2.1, n-z.2.1, finish z, n-finish z}

def Rich (X d L : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ x ∈ A, x < 2*X) → L ≤ 8*A.card →
    ∃ x ∈ A, ∃ h : ℕ, 1 ≤ h ∧ h^4 ≤ X ∧ x+d*h^2 ∈ A

lemma side (S : Finset ℕ) (n : ℕ) (hs : 2 ≤ S.card) :
    ∃ A ⊆ S, S.card ≤ 4*A.card ∧ ∀ x ∈ A, ∀ y ∈ A, x+y ≠ n := by
  let B := S.erase (n/2)
  have hb : S.card ≤ B.card + 1 := by
    by_cases h : n/2 ∈ S
    · exact (card_erase_add_one h).symm.le
    · simp [B, erase_eq_of_notMem h]
  have hc := card_filter_add_card_filter_not (s := B) (fun x => 2*x < n)
  by_cases h : S.card ≤ 4 * (B.filter fun x => 2*x < n).card
  · refine ⟨_, (filter_subset _ B).trans (erase_subset _ _), h, ?_⟩
    intro x hx y hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · refine ⟨B.filter fun x => ¬ 2*x < n, (filter_subset _ B).trans (erase_subset _ _), by omega, ?_⟩
    intro x hx y hy
    simp only [B, mem_filter, mem_erase] at hx hy
    omega

def Good (D A : Finset ℕ) (n X : ℕ) (z : Triple) : Prop :=
  z.1 ∈ D ∧ z.2.1 ∈ A ∧ 1 ≤ z.2.2 ∧ z.2.2^4 ≤ X ∧ finish z ∈ A ∧ (pts n z).card = 4

set_option maxHeartbeats 1000000 in
lemma pack (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d) (n X L : ℕ) (hn : n ≤ 2*X)
    (hrich : ∀ d ∈ D, Rich X d L) (R : Finset (ℕ × ℕ))
    (hr : ∀ p ∈ R, p.1 ∈ D) (A : Finset ℕ) (ha : ∀ x ∈ A, x < n)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x+y ≠ n) (hl : L + 16 * R.card ≤ 8*A.card) :
    ∃ T : Finset Triple, (∀ z ∈ T, Good D A n X z) ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → Disjoint (pts n z) (pts n w)) ∧
      ∀ d : ℕ, (T.filter fun z => z.1=d).card = (R.filter fun p => p.1=d).card := by
  induction R using Finset.induction_on generalizing A with
  | empty => exact ⟨∅, by simp⟩
  | @insert p R hp ih =>
    rw [card_insert_of_notMem hp] at hl
    have hd' := hr p (mem_insert_self _ _)
    obtain ⟨x,hx,h,hh,h4,hy⟩ := hrich p.1 hd' A
      (fun t ht => (ha t ht).trans_le hn) (by omega)
    let y := x + p.1*h^2
    let z : Triple := (p.1,x,h)
    have hxy : x < y := Nat.lt_add_of_pos_right (Nat.mul_pos (hd _ hd') (by positivity))
    have hxn := ha x hx
    have hyn := ha y hy
    have hxx := hs _ hx _ hx
    have hyy := hs _ hy _ hy
    have hxy' := hs _ hx _ hy
    change y+y ≠ n at hyy
    change x+y ≠ n at hxy'
    have hz : Good D A n X z := by
      refine ⟨hd',hx,hh,h4,hy,?_⟩
      change ({x,n-x,y,n-y} : Finset ℕ).card = 4
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp only [mem_insert, mem_singleton] <;> omega
    let B := A \ {x,y}
    have hba : B ⊆ A := sdiff_subset
    have hb : L + 16*R.card ≤ 8*B.card := by
      have he : B.card + 2 = A.card := by
        rw [← card_pair hxy.ne]
        exact card_sdiff_add_card_eq_card (insert_subset hx (singleton_subset_iff.mpr hy))
      omega
    obtain ⟨T,ht,hdis,hcount⟩ := ih (fun r hr' => hr r (mem_insert_of_mem hr')) B
      (fun t ht => ha t (hba ht)) (fun t ht u hu => hs t (hba ht) u (hba hu)) hb
    have hzT : z ∉ T := by
      intro hmem
      have hxB : x ∈ B := (ht z hmem).2.1
      simp [B] at hxB
    have dz (w) (hw : w ∈ T) : Disjoint (pts n z) (pts n w) := by
      obtain ⟨_,hu,_,_,hv,_⟩ := ht w hw
      have hu' := hba hu
      have hv' := hba hv
      have h1 := hs _ hx _ hu'
      have h2 := hs _ hx _ hv'
      have h3 := hs y hy _ hu'
      have h4' := hs y hy _ hv'
      have h5 := ha _ hu'
      have h6 := ha _ hv'
      simp only [B,Finset.mem_sdiff,mem_insert,mem_singleton] at hu hv
      change Disjoint ({x,n-x,y,n-y} : Finset ℕ) {w.2.1,n-w.2.1,finish w,n-finish w}
      simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
      omega
    refine ⟨insert z T, ?_, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hz
      obtain ⟨h1,h2,h3,h4',h5,h6⟩ := ht w hw
      exact ⟨h1,hba h2,h3,h4',hba h5,h6⟩
    · intro w hw v hv hne
      rcases mem_insert.mp hw with rfl | hw <;> rcases mem_insert.mp hv with rfl | hv
      · exact (hne rfl).elim
      · exact dz _ hv
      · exact (dz _ hw).symm
      · exact hdis _ hw _ hv hne
    · intro d
      rw [filter_insert, filter_insert]
      simp only [show z.1 = p.1 from rfl]
      by_cases he : p.1 = d
      · rw [ite_eq_left he, ite_eq_left he, card_insert_of_notMem (fun h => hzT (mem_filter.mp h).1),
          card_insert_of_notMem (fun h => hp (mem_filter.mp h).1), hcount]
      · rw [ite_eq_right he, ite_eq_right he, hcount]

lemma allocate (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d) (n X : ℕ) (hn : n ≤ 2*X)
    (S : Finset ℕ) (ha : ∀ x ∈ S, x < n) (hs : 2 ≤ S.card)
    (hrich : ∀ d ∈ D, Rich X d S.card) :
    ∃ T : Finset Triple, (∀ z ∈ T, Good D S n X z) ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → Disjoint (pts n z) (pts n w)) ∧
      ∀ d ∈ D, (T.filter fun z => z.1=d).card = S.card / (16*(D.card+1)) := by
  obtain ⟨A,hAS,hsize,hside⟩ := side S n hs
  let K := S.card / (16*(D.card+1))
  let R := D ×ˢ range K
  have hR : ∀ p ∈ R, p.1 ∈ D := fun p hp => (mem_product.mp hp).1
  have hl : S.card + 16*R.card ≤ 8*A.card := by
    have h1 : 16*(D.card+1)*K ≤ S.card := Nat.mul_div_le _ _
    rw [show R = D ×ˢ range K from rfl, card_product, card_range]
    nlinarith
  obtain ⟨T,ht,hdis,hc⟩ := pack D hd n X S.card hn hrich R hR A
    (fun x hx => ha x (hAS hx)) hside hl
  refine ⟨T, ?_, hdis, ?_⟩
  · intro z hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ht z hz
    exact ⟨h1,hAS h2,h3,h4,hAS h5,h6⟩
  · intro d hd'
    rw [hc]
    have e : (R.filter fun p => p.1=d) = ({d} : Finset ℕ) ×ˢ range K := by
      ext p
      simp only [R,mem_filter,mem_product,mem_singleton]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.symm ▸ hd',h.2⟩,h.1⟩⟩
    rw [e,card_product,card_singleton,card_range,one_mul]

def Saving (c C : ℝ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ A : Finset ℕ, A ⊆ range M →
    (∀ a ∈ A, ∀ b ∈ A, ∀ m : ℕ, 1 ≤ m → b ≠ a + m^2) →
      (A.card:ℝ) ≤ C * (M:ℝ)^(1-c)

set_option maxHeartbeats 600000 in
lemma shortBound (c C : ℝ) (hcount : Saving c C) (X d : ℕ) (hx : 1 ≤ X)
    (A : Finset ℕ) (ha : ∀ x ∈ A, x < 2*X)
    (hf : ∀ x ∈ A, ∀ h : ℕ, 1 ≤ h → h^4 ≤ X → x + d*h^2 ∉ A) :
    (A.card:ℝ) * (X.sqrt:ℝ)^c ≤ (2+(d:ℝ))*X*C := by
  let M := X.sqrt
  let P := A ×ˢ range M
  let f := fun p : ℕ × ℕ => p.1 + d*p.2
  let B := (2+d)*X
  have hm : 1 ≤ M := Nat.sqrt_pos.mpr hx
  have hmap : ∀ p ∈ P, f p ∈ range B := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_range.mpr (show p.1 + d*p.2 < (2+d)*X by
      rw [add_mul]
      exact Nat.add_lt_add_of_lt_of_le (ha _ hu)
        (Nat.mul_le_mul_left _ ((mem_range.mp hv).le.trans (Nat.sqrt_le_self _))))
  have hbound (t : ℕ) :
      ((P.filter fun p => f p = t).card:ℝ) ≤ C * (M:ℝ)^(1-c) := by
    let F := P.filter fun p => f p = t
    have hF (p : ℕ × ℕ) (hp : p ∈ F) : p.1 ∈ A ∧ p.2 ∈ range M ∧ p.1 + d*p.2 = t := by
      simp only [F,P,f,mem_filter,mem_product] at hp
      exact ⟨hp.1.1,hp.1.2,hp.2⟩
    have hi : (F.image Prod.snd).card = F.card := by
      apply card_image_of_injOn
      intro p hp q hq he
      have eq := (hF p hp).2.2.trans (hF q hq).2.2.symm
      rw [show p.2 = q.2 from he] at eq
      exact Prod.ext (Nat.add_right_cancel eq) he
    change (F.card:ℝ) ≤ _
    rw [← hi]
    apply hcount M hm
    · intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      exact (hF p hp).2.1
    · intro a ha' b hb' m hm' he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha'
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb'
      obtain ⟨hu,_,he1⟩ := hF p hp
      obtain ⟨hv,hv',he2⟩ := hF q hq
      have hm2 : m^2 ≤ M := by have := mem_range.mp hv'; omega
      have hm4 : m^4 ≤ X := by
        rw [show 4 = 2+2 from rfl, pow_add]
        exact (Nat.mul_le_mul hm2 hm2).trans (Nat.sqrt_le X)
      apply hf _ hv m hm' hm4
      rw [he, mul_add] at he2
      have he3 : q.1 + d*m^2 = p.1 := by omega
      rwa [he3]
  have ht : (A.card:ℝ) * M ≤ (2+(d:ℝ))*X*(C*(M:ℝ)^(1-c)) := by
    have hv := sum_le_sum (s := range B) (fun t _ => hbound t)
    have he := card_eq_sum_card_fiberwise (s := P) (t := range B) (f := f) hmap
    rw [← Nat.cast_sum, ← he, sum_const, card_range, nsmul_eq_mul] at hv
    simpa only [P, B, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hv
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm0 (1-c))
  change (A.card:ℝ) * (M:ℝ)^c * _ ≤ _
  rw [mul_assoc, ← Real.rpow_add hm0, show c+(1-c)=1 by ring, Real.rpow_one, mul_assoc _ C]
  exact ht

lemma eventuallyLog (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ 2 ≤ δ * (X:ℝ)^c := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 hc).bound hδ
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with X hX
  simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (X:ℝ))),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hX

lemma eventuallyRoot (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ 2 ≤ δ * (X.sqrt:ℝ)^c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventuallyLog c (δ/16) hc (by positivity))
  filter_upwards [eventually_ge_atTop (max N 2 * max N 2)] with X hX
  have hm := Nat.le_sqrt.mpr hX
  have hm2 : 2 ≤ X.sqrt := by omega
  have hx : 1 ≤ X := by have := Nat.sqrt_le_self X; omega
  have hle : X ≤ X.sqrt^4 := by
    have he : X.sqrt.succ ≤ X.sqrt^2 := by rw [Nat.succ_eq_add_one]; nlinarith
    exact (Nat.lt_succ_sqrt X).le.trans ((Nat.mul_le_mul he he).trans_eq (by ring))
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_le_log (by linarith : 0 < (X:ℝ))
    (show (X:ℝ) ≤ (X.sqrt:ℝ)^4 by exact_mod_cast hle)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hp := pow_le_pow_left₀ (Real.log_nonneg hx1) hl 2
  linarith only [hp,hN X.sqrt (by omega)]

lemma richEventually (c C η : ℝ) (hc : 0 < c) (hC : 0 < C) (hη : 0 < η)
    (hcount : Saving c C) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, η * X ≤ (L:ℝ) * Real.log X ^ 2 → Rich X d L := by
  let δ := η / (16 * ((2+(d:ℝ))*C))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventuallyRoot c δ hc hd, eventually_ge_atTop 1] with X hlog hx
  intro L hL A ha hA
  by_contra! hf
  have h := shortBound c C hcount X d hx A ha hf
  have hA' : (L:ℝ) ≤ 8 * (A.card:ℝ) := by exact_mod_cast hA
  have he : 8 * ((2+(d:ℝ))*X*C) * δ = η * X / 2 := by
    unfold δ
    have hp : 0 < 2+(d:ℝ) := by positivity
    field_simp
    ring
  have hbad : η * X ≤ η * X / 2 := by
    calc
      _ ≤ (L:ℝ) * Real.log X ^ 2 := hL
      _ ≤ 8 * (A.card:ℝ) * (δ * (X.sqrt:ℝ)^c) :=
        mul_le_mul hA' hlog (sq_nonneg _) (by positivity)
      _ = 8 * ((A.card:ℝ) * (X.sqrt:ℝ)^c) * δ := by ring
      _ ≤ 8 * ((2+(d:ℝ))*X*C) * δ := by gcongr
      _ = _ := he
  linarith [show 0 < η * X by positivity]

lemma quota (B : ℕ) (hB : 2 ≤ B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, η * X ≤ (L:ℝ) * Real.log X ^ 2 →
      2 ≤ L ∧ η / (2*B) * X ≤ ((L / B : ℕ):ℝ) * Real.log X ^ 2 := by
  have hb : 0 < B := by omega
  filter_upwards [eventuallyLog 1 (η / (B:ℝ)) one_pos (by positivity),
    eventually_ge_atTop 2] with X hlog hx
  intro L hL
  rw [Real.rpow_one, div_mul_eq_mul_div] at hlog
  have hp : 0 < (B:ℝ) := by positivity
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hbL : B ≤ L := by
    have he := ((le_div_iff₀ hp).mp hlog).trans hL
    rw [mul_comm _ (B:ℝ)] at he
    exact_mod_cast le_of_mul_le_mul_right he (sq_pos_of_pos hl)
  refine ⟨by omega, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hq : L ≤ L/B * (2*B) := by
    have hs := Nat.lt_mul_div_succ L hb
    have h1 : 1 ≤ L / B := Nat.div_pos hbL hb
    nlinarith [Nat.mul_le_mul_left B h1]
  have hq' : (L:ℝ) ≤ ((L/B:ℕ):ℝ)*(2*(B:ℝ)) := by exact_mod_cast hq
  exact hL.trans ((mul_le_mul_of_nonneg_right hq' (sq_nonneg _)).trans_eq (by ring))

end Conjectures.Goldbach.SimultaneousSquareStepsPrimePackings_aux

open Conjectures.Goldbach.SimultaneousSquareStepsPrimePackings_aux

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.SimultaneousSquareStepsPrimePackings : (by
  classical
  exact
    ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d) → ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ∈ Finset.Ioc X (2*X),
      ∀ S : Finset ℕ, (∀ x ∈ S, x < n ∧ Nat.Prime x ∧ Nat.Prime (n-x)) →
      η*(X : ℝ) ≤ (S.card : ℝ)*Real.log X ^ 2 →
      let pts := fun z : ℕ × ℕ × ℕ =>
        let y := z.2.1 + z.1*z.2.2^2
        ({z.2.1, n-z.2.1, y, n-y} : Finset ℕ)
      ∃ T : Finset (ℕ × ℕ × ℕ),
        (∀ z ∈ T, z.1 ∈ D ∧ z.2.1 ∈ S ∧ 1 ≤ z.2.2 ∧ z.2.2^4 ≤ X ∧
          z.2.1 + z.1*z.2.2^2 ∈ S ∧ (pts z).card = 4) ∧
        (∀ z ∈ T, ∀ w ∈ T, z ≠ w → Disjoint (pts z) (pts w)) ∧
        ∀ d ∈ D, c * X ≤ (((T.filter fun z => z.1=d).card : ℝ) * Real.log X ^ 2)) := by
  classical
  intro D hd η hη
  obtain ⟨c,C,hc,hc0⟩ := OAI.SquareDifference.nat_power_saving
  have hcount : Saving c (max 1 C) := by
    intro M hm A ha hf
    exact (hc0 M hm A ha hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  let B := 16*(D.card+1)
  have hb : 2 ≤ B := by unfold B; omega
  have hev : ∀ᶠ X : ℕ in atTop, ∀ d ∈ D, ∀ L : ℕ,
      η * X ≤ (L:ℝ) * Real.log X ^ 2 → Rich X d L :=
    (eventually_all_finset D).mpr fun d _ => richEventually _ _ _ hc hC hη hcount d
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hev.and (quota B hb η hη))
  refine ⟨η / (2*(B:ℝ)), by unfold B; positivity, N, ?_⟩
  intro X hx n hn S hs hsize
  obtain ⟨hr,hq⟩ := hN X hx
  obtain ⟨hs2,hquota⟩ := hq S.card hsize
  obtain ⟨T,ht,hdis,hcard⟩ := allocate D hd n X (mem_Ioc.mp hn).2 S
    (fun x h => (hs x h).1) hs2 (fun d h => hr d h S.card hsize)
  refine ⟨T, ht, hdis, ?_⟩
  intro d h
  rw [hcard d h]
  exact hquota
