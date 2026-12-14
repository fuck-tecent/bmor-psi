import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ManySmall
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.FiveSmall

noncomputable section
open Finset
namespace RadicalSieve

variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {L : ℝ} {A T : Finset ι}

theorem small_sub (w : ι → ℝ) (L : ℝ) (A : Finset ι) : small w L A ⊆ A :=
  filter_subset ..

theorem low_sub (hw : ∀ x ∈ A, 0 ≤ w x) (ht : T ∈ low w L A) :
    T ⊆ small w L A := by
  obtain ⟨ha,hl⟩ := mem_low.mp ht
  intro x hx
  refine mem_filter.mpr ⟨ha hx, lt_of_le_of_lt ?_ hl⟩
  simpa [mass] using mass_mono (w:=w) (A:=T)
    (fun y hy => hw y (ha hy)) (singleton_subset_iff.mpr hx)

theorem alt_small (L : ℝ) (hw : ∀ x ∈ A, 0 ≤ w x) :
    alt w L A = alt w L (small w L A) := by
  have h : low w L A = low w L (small w L A) := by
    ext T
    constructor
    · exact fun ht => mem_low.mpr ⟨low_sub hw ht,(mem_low.mp ht).2⟩
    · intro ht
      obtain ⟨hs,hm⟩ := mem_low.mp ht
      exact mem_low.mpr ⟨hs.trans (small_sub ..),hm⟩
  exact congrArg (fun B => ∑ T ∈ B, sign T) h

theorem alt_zero (hn : T.Nonempty) (hw : ∀ x ∈ T, 0 ≤ w x) (ht : mass w T < L) :
    alt w L T = 0 := by
  have h : low w L T = T.powerset :=
    filter_eq_self.mpr fun _ h => (mass_mono hw (mem_powerset.mp h)).trans_lt ht
  unfold alt
  rw [h,sign_total hn]

theorem alt_two (hc : T.card = 2) (hL : 0 < L) (hw : ∀ x ∈ T, w x < L)
    (hu : L ≤ mass w T) : alt w L T = -1 := by
  have h₂ : ∀ S ∈ low w L T, S.card ≤ 2 := fun _ hs =>
    (card_le_card (mem_low.mp hs).1).trans_eq hc
  have he : (low w L T).filter (fun S => S.card = 2) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨h,e⟩ := mem_filter.mp hs
    obtain ⟨hsub,hsm⟩ := mem_low.mp h
    have ht := eq_of_subset_of_card_le hsub (by omega)
    exact (not_lt.mpr hu) (ht ▸ hsm)
  rw [alt_of_two hL hw h₂,he,hc]
  norm_num

theorem charge_sum_nonneg (w : ι → ℝ) (L : ℝ) (A : Finset ι) :
    0 ≤ ∑ T ∈ mid w L A, charge w L T := sum_nonneg fun _ _ => charge_nonneg ..

theorem mixed (hA : 3 ≤ A.card) (hodd : Odd A.card)
    {B : ℝ} (hL : 0 < L) (hl : L ≤ B)
    (hu : mass w A < 2*B + L)
    (hw : ∀ x ∈ A, 0 ≤ w x)
    (hgap : ∀ x ∈ A, L ≤ w x → B ≤ w x)
    (hlarge : ∃ x ∈ A, L ≤ w x) :
    alt w L A ≤ ∑ T ∈ mid w L A, charge w L T := by
  let S := small w L A
  have hS : S ⊆ A := small_sub ..
  have hs : ∀ x ∈ S, w x < L := fun _ hx => (mem_filter.mp hx).2
  have hbig : ∀ x ∈ A \ S, B ≤ w x := by
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact hgap _ ha (le_of_not_gt fun h => hn (mem_filter.mpr ⟨ha,h⟩))
  have hbt : ((A \ S).card:ℝ)*B ≤ mass w (A \ S) := by
    simpa only [sum_const,nsmul_eq_mul,mass] using
      (sum_le_sum (s:=A \ S) (f:=fun _ => B) (g:=w) hbig)
  have hbp : 0 < B := hL.trans_le hl
  have hn : 1 ≤ (A \ S).card := by
    obtain ⟨x,hx,h⟩ := hlarge
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h' => not_lt.mpr h (hs _ h')⟩⟩
  have hrest : L ≤ mass w (A \ S) :=
    hl.trans ((le_mul_of_one_le_left hbp.le (Nat.one_le_cast.mpr hn)).trans hbt)
  have hm := mass_sdiff w hS
  have hc : (A \ S).card ≤ 2 := by
    by_contra! hf
    have hz : (3:ℝ) ≤ (A \ S).card := by exact_mod_cast (show 3 ≤ (A \ S).card by omega)
    have hp : 0 ≤ mass w S := sum_nonneg (fun x hx => hw x (hS hx))
    linarith [mul_le_mul_of_nonneg_right hz hbp.le]
  have hcn := card_sdiff_of_subset hS
  rw [alt_small L hw]
  change alt w L S ≤ _
  by_cases h : mass w S < L
  · rw [alt_zero (card_pos.mp (by omega)) (fun x hx => hw x (hS hx)) h]
    exact charge_sum_nonneg ..
  have hmain := le_of_not_gt h
  have h1 : (A \ S).card = 1 := by
    by_contra h2
    have hz : (2:ℝ) ≤ (A \ S).card := by exact_mod_cast (show 2 ≤ (A \ S).card by omega)
    linarith [mul_le_mul_of_nonneg_right hz hbp.le]
  by_cases h₄ : 4 ≤ S.card
  · have hh : S ∈ mid w L A := mem_mid.mpr ⟨hS,hmain,hrest⟩
    refine le_trans ?_ (single_le_sum (f:=charge w L) (fun _ _ => charge_nonneg ..) hh)
    rw [charge, if_pos ⟨h₄,hs⟩]
    exact le_max_right ..
  obtain ⟨j,hj⟩ := hodd
  rw [alt_two (by omega) hL hs hmain]
  exact (by norm_num : (-1:ℝ) ≤ 0).trans (charge_sum_nonneg ..)

/-- A lower bound valid for every factor pattern. The scale conditions
are met, for example, by total weight 22 and the excluded band (7,8). -/
theorem minorant {B : ℝ} (hL : 0 < L) (hl : L ≤ B)
    (hb : 3*L < mass w A) (hu : mass w A < 2*B + L) (hu' : mass w A < 7*L/2)
    (hw : ∀ x ∈ A, 0 ≤ w x)
    (hgap : ∀ x ∈ A, L ≤ w x → B ≤ w x) :
    (∑ T ∈ A.powerset, weight w L A T) ≤ if A.card = 1 then 1 else 0 := by
  have hn : A.Nonempty := by
    by_contra! he
    rw [he] at hb
    simp only [mass,sum_empty] at hb
    linarith
  rw [weight_total hn (by linarith)]
  by_cases h1 : A.card = 1
  · rw [if_pos h1]
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    subst A
    have h : L < w x := by simp only [mass,sum_singleton] at hb; linarith
    have he : low w L {x} = {∅} := by
      ext T
      constructor
      · intro ht
        obtain ⟨ht,hm⟩ := mem_low.mp ht
        rcases subset_singleton_iff.mp ht with ht|ht
        · exact mem_singleton.mpr ht
        · rw [ht,mass,sum_singleton] at hm
          exact False.elim (not_lt.mpr h.le hm)
      · intro ht
        rw [mem_singleton.mp ht]
        exact mem_low.mpr ⟨empty_subset _,by simpa [mass] using hL⟩
    have ha : alt w L {x} = 1 := by simp [alt,he,sign]
    have hsig : sign {x} = -1 := by simp [sign]
    rw [ha,hsig]
    linarith [charge_sum_nonneg w L {x}]
  rw [if_neg h1]
  rcases Nat.even_or_odd A.card with he|ho
  · have hsig : sign A = 1 := he.neg_one_pow
    rw [hsig]
    linarith [charge_sum_nonneg w L A]
  have hsig : sign A = -1 := ho.neg_one_pow
  rw [hsig]
  suffices h : alt w L A ≤ ∑ T ∈ mid w L A, charge w L T by linarith
  have hc : 3 ≤ A.card := by obtain ⟨j,hj⟩ := ho; omega
  by_cases hh : ∃ x ∈ A, L ≤ w x
  · exact mixed hc ho hL hl hu hw hgap hh
  have hs : ∀ x ∈ A, w x < L := fun x hx => lt_of_not_ge (fun h => hh ⟨x,hx,h⟩)
  by_cases h7 : 7 ≤ A.card
  · exact many_small h7 hb.le hu' hw hs
  have h4 : 4 ≤ A.card := by
    by_contra! he
    have h : (A.card:ℝ) ≤ 3 := by exact_mod_cast (show A.card ≤ 3 by omega)
    linarith [small_sum hs,mul_le_mul_of_nonneg_right h hL.le]
  obtain ⟨j,hj⟩ := ho
  exact (five_small (by omega) hb.le hL hs).trans (charge_sum_nonneg ..)

end RadicalSieve
end
