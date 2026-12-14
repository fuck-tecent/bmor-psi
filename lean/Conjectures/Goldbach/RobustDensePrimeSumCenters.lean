import Mathlib
import Conjectures.Goldbach.CentralSecondMoment

open Finset
namespace DyadicPairs
noncomputable section

def window (x : ℕ) := (Icc x (2*x)).filter Even
def pairs (A B : Finset ℕ) (n : ℕ) :=
  (A ×ˢ B).filter fun z => z.1 + z.2 = n
def mass (A B : Finset ℕ) (Y n : ℕ) : ℝ :=
  ((pairs A B n).card : ℝ) * Real.log Y ^ 2

def good (x Y : ℕ) (A : Finset ℕ) :=
  ∀ p ∈ A, p.Prime ∧ 2 < p ∧ x ≤ 2*p ∧ p ≤ x ∧ Y ≤ p^2

lemma lands {x Y : ℕ} {A B : Finset ℕ} (ha : good x Y A) (hb : good x Y B)
    (z : ℕ × ℕ) (hz : z ∈ A ×ˢ B) : z.1 + z.2 ∈ window x := by
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  obtain ⟨hp,ht,hp1,hp2,_⟩ := ha _ h1
  obtain ⟨hq,hu,hq1,hq2,_⟩ := hb _ h2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
    (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega))⟩

lemma halfLog {Y p : ℕ} (hy : 1 ≤ Y) (hp : Y ≤ p^2) :
    Real.log Y ≤ 2 * Real.log p := by
  have h := Real.log_le_log (show (0:ℝ) < Y by exact_mod_cast hy)
    (show (Y:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hp)
  simpa [Real.log_pow] using h

lemma pair_bound {x Y : ℕ} {A B : Finset ℕ} (hy : 1 ≤ Y)
    (ha : good x Y A) (hb : good x Y B) (n : ℕ) :
    mass A B Y n ≤ 4 * GoldbachFiniteSieve.centralMass n := by
  let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
  let T := (range (n+1)).filter (fun k => n ≤ 3*k ∧ 3*k ≤ 2*n)
  have hw (p : ℕ) : 0 ≤ w p := by
    unfold w
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hi : Set.InjOn Prod.fst (pairs A B n : Set (ℕ × ℕ)) := by
    rintro ⟨p,q⟩ h ⟨r,s⟩ k e
    obtain ⟨_,hp⟩ := mem_filter.mp h
    obtain ⟨_,hr⟩ := mem_filter.mp k
    dsimp only at hp hr e
    exact Prod.ext e (show q = s by omega)
  have hs : (pairs A B n).image Prod.fst ⊆ T := by
    intro p h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨hz,he⟩ := mem_filter.mp hab
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    obtain ⟨_,_,h3,h4,_⟩ := ha _ h1
    obtain ⟨_,_,h5,h6,_⟩ := hb _ h2
    simp only [T, mem_filter, mem_range]
    dsimp only at *
    omega
  calc
    _ = ∑ _z ∈ pairs A B n, Real.log Y ^ 2 := by simp [mass]
    _ ≤ ∑ z ∈ pairs A B n, 4 * (w z.1 * w (n-z.1)) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hm,he⟩ := mem_filter.mp hz
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      obtain ⟨hp,_,_,_,hp'⟩ := ha _ h1
      obtain ⟨hq,_,_,_,hq'⟩ := hb _ h2
      have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hy)
      simp only [show n-z.1 = z.2 by omega,w,ite_eq_left hp,ite_eq_left hq]
      have h := halfLog hy hp'
      linarith only [mul_le_mul h (halfLog hy hq') hl (hl.trans h)]
    _ = 4 * ∑ p ∈ (pairs A B n).image Prod.fst, w p * w (n-p) := by
      rw [sum_image hi, mul_sum]
    _ ≤ 4 * ∑ p ∈ T, w p * w (n-p) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun p _ _ => mul_nonneg (hw p) (hw _))) (by norm_num)
    _ = _ := rfl

theorem energy :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ x ≥ N, ∀ Y : ℕ, 1 ≤ Y →
      ∀ A B : Finset ℕ, good x Y A → good x Y B →
      (∑ n ∈ window x, mass A B Y n ^ 2) ≤ K * (x:ℝ)^3 := by
  obtain ⟨K,hK,N,hN⟩ := Conjectures.Goldbach.CentralSecondMoment
  refine ⟨16*K,by positivity,N,fun x hx Y hy A B ha hb => ?_⟩
  have he : (∑ n ∈ window x, GoldbachFiniteSieve.centralMass n ^ 2) ≤ K*(x:ℝ)^3 := hN x hx
  calc
    _ ≤ ∑ n ∈ window x, 16 * GoldbachFiniteSieve.centralMass n ^ 2 := by
      refine sum_le_sum fun n _ => ?_
      have h := pow_le_pow_left₀ (show 0 ≤ mass A B Y n by unfold mass; positivity)
        (pair_bound hy ha hb n) 2
      linarith only [h]
    _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)
end
end DyadicPairs

open Finset
namespace DyadicPairs
noncomputable section

lemma total {x : ℕ} {A B : Finset ℕ} (ha : good x x A) (hb : good x x B) :
    ∑ n ∈ window x, mass A B x n = (A.card : ℝ) * B.card * Real.log x ^ 2 := by
  have h : (A ×ˢ B).card = ∑ n ∈ window x, (pairs A B n).card :=
    card_eq_sum_card_fiberwise (f := fun z => z.1+z.2) (fun z hz => lands ha hb z hz)
  rw [card_product] at h
  simp only [mass, ← sum_mul, ← Nat.cast_sum, ← h, Nat.cast_mul]

lemma primeBudget {x : ℕ} {A : Finset ℕ} (hx : 1 ≤ x) (ha : good x x A) :
    (A.card : ℝ) * Real.log x ≤ (2 * Real.log 4) * x := by
  have sub : A ⊆ (Ioc 0 ⌊(x:ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨h,_,_,hu,_⟩ := ha p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,by simpa⟩,h⟩
  calc
    _ = ∑ _p ∈ A, Real.log x := by simp
    _ ≤ ∑ p ∈ A, 2 * Real.log p := sum_le_sum fun p hp => halfLog hx (ha p hp).2.2.2.2
    _ ≤ 2 * Chebyshev.theta x := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))) (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) (by norm_num)

lemma selectMany {x : ℕ} (hx : 0 < (x:ℝ)) {K η c : ℝ}
    (hk : 0 < K) (hc : 0 < c) (h1 : c ≤ η^2/4) (h2 : c ≤ (η^2/2)^2 / K)
    (f : ℕ → ℝ) (ht : η^2*(x:ℝ)^2 ≤ ∑ n ∈ window x, f n)
    (he : (∑ n ∈ window x, f n ^ 2) ≤ K * (x:ℝ)^3) :
    c*x ≤ (((window x).filter fun n => c*x ≤ f n).card : ℝ) := by
  let S := (window x).filter fun n => c*x ≤ f n
  let T := (window x).filter fun n => ¬ c*x ≤ f n
  have hcard : (T.card : ℝ) ≤ 2*x := by
    have h : T.card ≤ (Icc x (2*x)).card := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
    have : 0 < x := by exact_mod_cast hx
    rw [Nat.card_Icc] at h
    exact_mod_cast (show T.card ≤ 2*x by omega)
  have low : (∑ n ∈ T, f n) ≤ 2*x*(η^2/4*x) := by
    calc
      _ ≤ ∑ _n ∈ T, c*x := sum_le_sum fun n hn => le_of_not_ge (mem_filter.mp hn).2
      _ = (T.card:ℝ)*(c*x) := by simp
      _ ≤ _ := mul_le_mul hcard (mul_le_mul_of_nonneg_right h1 hx.le) (by positivity) (by positivity)
  have split : (∑ n ∈ S, f n) + ∑ n ∈ T, f n = ∑ n ∈ window x, f n :=
    sum_filter_add_sum_filter_not _ _ _
  have high : η^2/2*x^2 ≤ ∑ n ∈ S, f n := by linarith
  have hcs : (∑ n ∈ S, f n)^2 ≤ (S.card:ℝ)*∑ n ∈ S, f n ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  have hsmall := (sum_le_sum_of_subset_of_nonneg (f := fun n => f n ^ 2)
    (show S ⊆ window x from filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans he
  apply le_of_mul_le_mul_right _ (show 0 < K*(x:ℝ)^3 by positivity)
  calc
    _ = c*K * (x:ℝ)^4 := by ring
    _ ≤ (η^2/2)^2 * (x:ℝ)^4 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp h2) (by positivity)
    _ = (η^2/2*x^2)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) high 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)))

lemma deletion {x : ℕ} (hx : 1 ≤ x) {A B : Finset ℕ} (ha : good x x A) (hb : good x x B)
    {c : ℝ} (hc : 0 < c) (S : Finset ℕ) (hs : S ⊆ window x)
    (hbig : ∀ n ∈ S, c*x ≤ mass A B x n)
    (D E : Finset ℕ) (hd : D ⊆ A) (he : E ⊆ B) :
    ((S.filter fun n => 2 * mass (A \ D) (B \ E) x n < c*x).card : ℝ) ≤
      (4 * Real.log 4 / c) * ((D.card:ℝ) + E.card) * Real.log x := by
  let f := mass A B x
  let g := mass (A \ D) (B \ E) x
  let T := S.filter fun n => 2 * g n < c*x
  have hpos : (0:ℝ) < x := by exact_mod_cast hx
  have hl := Real.log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hx)
  have hg : ∀ n, g n ≤ f n := by
    intro n
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (product_subset_product sdiff_subset sdiff_subset)))) (sq_nonneg _)
  have hcost : (T.card:ℝ)*(c*x) ≤ 2*((A.card:ℝ)*B.card*Real.log x^2 -
      ((A \ D).card:ℝ)*(B \ E).card*Real.log x^2) := by
    calc
      _ = ∑ _n ∈ T, c*x := by simp
      _ ≤ ∑ n ∈ T, 2 * (f n - g n) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn',h⟩ := mem_filter.mp hn
        have hh : c*x ≤ f n := hbig n hn'
        linarith only [hh,h]
      _ ≤ ∑ n ∈ window x, 2 * (f n - g n) := sum_le_sum_of_subset_of_nonneg
        ((filter_subset _ _).trans hs) fun n _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (hg n))
      _ = _ := by
        have ha' : good x x (A \ D) := fun p h => ha p (sdiff_subset h)
        have hb' : good x x (B \ E) := fun p h => hb p (sdiff_subset h)
        rw [← mul_sum, sum_sub_distrib, total ha hb, total ha' hb']
  have hda : ((A \ D).card:ℝ) = A.card - (D.card:ℝ) :=
    eq_sub_of_add_eq (by exact_mod_cast card_sdiff_add_card_eq_card hd)
  have heb : ((B \ E).card:ℝ) = B.card - (E.card:ℝ) :=
    eq_sub_of_add_eq (by exact_mod_cast card_sdiff_add_card_eq_card he)
  rw [hda,heb] at hcost
  apply le_of_mul_le_mul_right _ (mul_pos hc hpos)
  refine hcost.trans ?_
  have h1 := mul_le_mul_of_nonneg_left (primeBudget hx ha)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) E.card) hl)
  have h2 := mul_le_mul_of_nonneg_left (primeBudget hx hb)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) hl)
  rw [show 4 * Real.log 4 / c * ((D.card:ℝ)+E.card) * Real.log x * (c*x) =
    4 * Real.log 4 * ((D.card:ℝ)+E.card) * Real.log x * x by field_simp]
  linarith only [h1,h2,show 0 ≤ (D.card:ℝ)*E.card*Real.log x^2 by positivity]

end
end DyadicPairs

open DyadicPairs

theorem Conjectures.Goldbach.RobustDensePrimeSumCenters : (by
  classical
  exact
    ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let L := Real.log X
      let P := (Finset.Ioc (X/2) X).filter Nat.Prime
      let R := fun (A B : Finset ℕ) (n : ℕ) => ((A ×ˢ B).filter fun z => z.1+z.2=n).card
      ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → η*X ≤ A.card*L → η*X ≤ B.card*L →
      ∃ S : Finset ℕ, c*X ≤ (S.card : ℝ) ∧
        (∀ n ∈ S, X < n ∧ n ≤ 2*X ∧ Even n ∧ c*X ≤ (R A B n : ℝ)*L^2) ∧
        ∀ D E : Finset ℕ, D ⊆ A → E ⊆ B →
          ((((S.filter fun n => 2*(R (A \ D) (B \ E) n : ℝ)*L^2 < c*X).card : ℝ))) ≤
            C * ((D.card : ℝ)+E.card) * L) := by
  intro η hη
  obtain ⟨K,hk,N,hN⟩ := energy
  let c := min (η^2/4) ((η^2/2)^2/K)
  have hc : 0 < c := by unfold c; positivity
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c,4 * Real.log 4 / c,hc,by positivity,max N 8,?_⟩
  intro x hx L P R A B hA hB ha hb
  have hx8 : 8 ≤ x := (le_max_right ..).trans hx
  have hx1 : 1 ≤ x := by omega
  have hxp : (0:ℝ) < x := by exact_mod_cast hx1
  have hgood (U : Finset ℕ) (hu : U ⊆ P) : good x x U := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp (hu hp)
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact ⟨pr,by omega,by omega,hr,by nlinarith [show 2 ≤ p by omega,show x ≤ 2*p by omega]⟩
  have ga := hgood A hA
  have gb := hgood B hB
  have ht : η^2*(x:ℝ)^2 ≤ ∑ n ∈ window x, mass A B x n := by
    rw [total ga gb]
    unfold L at ha hb
    linarith only [mul_le_mul ha hb (by positivity) ((show 0 ≤ η*x by positivity).trans ha)]
  let S := (window x).filter fun n => c*x ≤ mass A B x n
  have hs : ∀ n ∈ S, c*x ≤ mass A B x n := fun n hn => (mem_filter.mp hn).2
  refine ⟨S,selectMany hxp hk hc (min_le_left ..) (min_le_right ..) _ ht
    (hN x ((le_max_left ..).trans hx) x hx1 A B ga gb),?_,?_⟩
  · intro n hn
    have h := hs n hn
    obtain ⟨hi,hev⟩ := mem_filter.mp (mem_filter.mp hn).1
    refine ⟨?_,(mem_Icc.mp hi).2,hev,h⟩
    have hnz : (pairs A B n).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      simp only [mass,he,card_empty,Nat.cast_zero,zero_mul] at h
      exact (mul_pos hc hxp).not_ge h
    obtain ⟨z,hz⟩ := hnz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have h3 := (mem_Ioc.mp (mem_filter.mp (hA h1)).1).1
    have h4 := (mem_Ioc.mp (mem_filter.mp (hB h2)).1).1
    omega
  · intro D E hd he
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (deletion hx1 ga gb hc S (filter_subset _ _) hs D E hd he)
    intro n hn
    obtain ⟨hm,hl⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hm,by simpa only [L,R,mass,pairs,mul_assoc] using hl⟩
