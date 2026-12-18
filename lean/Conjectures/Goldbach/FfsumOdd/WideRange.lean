import Conjectures.Goldbach.FfsumOdd.WideSample
import Conjectures.Goldbach.FfsumOdd.WideProducts

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Sieve away repetitions in the part left after removing the gcd
with the prescribed modulus. Two failures at the same prime in
one class agree modulo the modulus times the square of that prime.
-/

variable {I P R S T : Poly} {n j s e : ℕ} {u : BoxData I j}

def repeatAt (I P R : Poly) : Prop :=
  ∃ a : Poly, IsCoprime P a ∧ I*P^2 ∣ a*R

theorem repeat_dvd (h : repeatAt I P R) : P^2 ∣ R := by
  obtain ⟨a,ha,hd⟩ := h
  exact ha.pow_left.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hd)

theorem repeat_diff (hi : I ≠ 0) (hr : repeatAt I P R) (hs : repeatAt I P S)
    (hd : I ∣ R-S) : I*P^2 ∣ R-S := by
  obtain ⟨a,ha,h₁⟩ := hr
  obtain ⟨b,hb,h₂⟩ := hs
  obtain ⟨z,hz⟩ := hd
  have he : I*P^2 ∣ I*((a*b)*z) := by
    rw [show I*((a*b)*z)=b*(a*R)-a*(b*S) by linear_combination -a*b*hz]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  rw [hz,mul_dvd_mul_iff_left hi]
  exact (ha.mul_right hb).pow_left.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hi).mp he)

theorem repeat_of_excluded (hi : I.Monic) (hr : R ∈ monics n)
    (h : R ∉ residual I n) :
    ∃ P : Poly, P.Monic ∧ Irreducible P ∧ repeatAt I P R := by
  let G := GCDMonoid.gcd R I
  let T := R/G
  let a := I/G
  have hg := gcd_ne_zero_of_right (a := R) hi.ne_zero
  have ht : R = G*T := (EuclideanDomain.mul_div_cancel' hg
    (GCDMonoid.gcd_dvd_left R I)).symm
  have ha : I = G*a := (EuclideanDomain.mul_div_cancel' hg
    (GCDMonoid.gcd_dvd_right R I)).symm
  have he : a*R=I*T := by rw [ht,ha];ring
  have hn : ¬ Squarefree T := fun hs => h (mem_filter.mpr
    ⟨hr,T,hs,by rw [← he];exact dvd_mul_left _ _⟩)
  have hT : T ≠ 0 := left_div_gcd_ne_zero (mem_monics.mp hr).1.ne_zero
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hT] at hn
  push Not at hn
  obtain ⟨Q,hq,hd⟩ := hn
  obtain ⟨P,hm,hp,hdiv⟩ := exists_monic_irreducible_factor Q hq.not_isUnit
  have hd' : P^2 ∣ T := by rw [sq];exact (mul_dvd_mul hdiv hdiv).trans hd
  have hc : IsCoprime T a := isCoprime_div_gcd_div_gcd hi.ne_zero
  refine ⟨P,hm,hp,a,hc.of_isCoprime_of_dvd_left
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd'),?_⟩
  rw [he]
  exact mul_dvd_mul_left I hd'

theorem repeat_size (hi : I.Monic) (hp : P.Monic)
    (hn : j+I.natDegree+s=n) (u : BoxData I j) :
    ((box n u).filter (repeatAt I P)).card ≤ 𝓺^(s-2*P.natDegree) := by
  let A := (box n u).filter (repeatAt I P)
  have hM := hi.mul (hp.pow 2)
  have hdeg : (I*P^2).natDegree=I.natDegree+2*P.natDegree := by
    rw [natDegree_mul hi.ne_zero (hp.pow _).ne_zero,natDegree_pow]
  have hdiff (R S : Poly) (hr : R ∈ A) (hs : S ∈ A) :
      I*P^2 ∣ R-S ∧ R-S ∈ vectors (n-j) := by
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hm,he⟩ := mem_box.mp hr
    obtain ⟨hm',he'⟩ := mem_box.mp hs
    obtain ⟨hd,hh⟩ := (digits_eq hm hm' (by omega)).mp (he.trans he'.symm)
    exact ⟨repeat_diff hi.ne_zero hr' hs' hd,mem_vectors.mpr hh⟩
  change A.card ≤ _
  by_cases h : 2*P.natDegree ≤ s
  · by_cases hA : A.Nonempty
    · obtain ⟨S,hs⟩ := hA
      have hsub : A ⊆ box n (digits (I*P^2) j S) := by
        intro R hr
        have hm := (mem_box.mp (mem_filter.mp hr).1).1
        have hm' := (mem_box.mp (mem_filter.mp hs).1).1
        obtain ⟨hd,hh⟩ := hdiff _ _ hr hs
        exact mem_box.mpr ⟨hm,(digits_eq hm hm' (by omega)).mpr ⟨hd,mem_vectors.mp hh⟩⟩
      refine (card_le_card hsub).trans_eq ?_
      rw [box_card hM (by omega),hdeg,show n-j-(I.natDegree+2*P.natDegree)=s-2*P.natDegree by omega]
    rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    exact Nat.zero_le _
  rw [Nat.sub_eq_zero_of_le (by omega : s ≤ 2*P.natDegree),pow_zero]
  refine card_le_one.mpr fun R hr S hs => sub_eq_zero.mp ?_
  obtain ⟨hd,hh⟩ := hdiff R S hr hs
  by_contra he
  have := natDegree_le_of_dvd hd he
  have := short_degree hh he
  omega


theorem power_sum_short (hq : 5 ≤ 𝓺) (s : ℕ) :
    4*(∑ i ∈ range s, 𝓺^i) ≤ 𝓺^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := Nat.mul_le_mul_right (𝓺^s) hq
    rw [sum_range_succ,pow_succ',mul_add]
    omega

theorem degree_sum_short (hq : 5 ≤ 𝓺) (s : ℕ) :
    2*(∑ i ∈ Ico 1 s, (𝓺^(s-i)+𝓺^i)) ≤ 𝓺^s := by
  have he : ∑ i ∈ Ico 1 s, 𝓺^(s-i) = ∑ i ∈ Ico 1 s, 𝓺^i := by
    refine sum_bij (fun i _ => s-i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [mem_Ico] at *
      omega
    · intro i hi j hj h
      rw [mem_Ico] at hi hj
      omega
    · intro i hi
      rw [mem_Ico] at hi
      exact ⟨s-i,mem_Ico.mpr (by omega),by omega⟩
  have hv : ∑ i ∈ Ico 1 s, 𝓺^i ≤ ∑ i ∈ range s, 𝓺^i :=
    sum_le_sum_of_subset (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
  rw [sum_add_distrib,he]
  have := power_sum_short hq s
  omega

theorem repeat_by_degree (hi : I.Monic) (hn : j+I.natDegree+s=n) (u : BoxData I j)
    (he : e ∈ Ico 1 s) :
    ((primes e).biUnion fun P => (box n u).filter (repeatAt I P)).card ≤ 𝓺^(s-e)+𝓺^e := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ => 𝓺^(s-2*e)) ?_).trans ?_
  · intro P hp
    obtain ⟨hm,_,hd⟩ := mem_primes.mp hp
    simpa only [hd] using repeat_size hi hm hn u
  have hc : (primes e).card ≤ 𝓺^e := (card_le_card (show primes e ⊆ monics e from
    filter_subset _ _)).trans_eq (card_monics e)
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [← pow_add]
  obtain ⟨_,_⟩ := mem_Ico.mp he
  rcases le_total (2*e) s with h|h
  · rw [show e+(s-2*e)=s-e by omega]
    exact Nat.le_add_right _ _
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact Nat.le_add_left _ _

theorem residual_half (hq : 5 ≤ 𝓺) (hi : I.Monic)
    (hn : j+I.natDegree+s=n) (hl : n+2 ≤ 2*s) (u : BoxData I j) :
    𝓺^s ≤ 2 * ((box n u).filter (· ∈ residual I n)).card := by
  let E := (box n u).filter (· ∉ residual I n)
  have hs : E ⊆ (Ico 1 s).biUnion fun e => (primes e).biUnion fun P =>
      (box n u).filter (repeatAt I P) := by
    intro R hR
    obtain ⟨hr,he⟩ := mem_filter.mp hR
    have hR := (mem_filter.mp hr).1
    obtain ⟨P,hp,hp',hd⟩ := repeat_of_excluded hi hR he
    obtain ⟨hm,hl'⟩ := mem_monics.mp hR
    have hdeg := natDegree_le_of_dvd (repeat_dvd hd) hm.ne_zero
    rw [natDegree_pow,hl'] at hdeg
    exact mem_biUnion.mpr ⟨P.natDegree,mem_Ico.mpr ⟨hp'.natDegree_pos,by omega⟩,
      mem_biUnion.mpr ⟨P,mem_primes.mpr ⟨hp,hp',rfl⟩,mem_filter.mpr ⟨hr,hd⟩⟩⟩
  have h₁ := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun _ he => repeat_by_degree hi hn u he))
  have h₂ := degree_sum_short hq s
  have h₃ := card_filter_add_card_filter_not (s := box n u) (· ∈ residual I n)
  rw [box_card hi (by omega),show n-j-I.natDegree=s by omega] at h₃
  unfold E at h₁
  omega

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Lower bounds uniform in every residue, including residue zero. Prime
slots are longer than the auxiliary modulus, so their digit strings
can be inverted before the residual polynomial is chosen.
-/

open Windows

variable {B I X Y : Poly} {n d m t j y : ℕ} {u : BoxData I j}
    {D : Fin m → ℕ} {x : Fin m → Poly}

theorem slot_avoids (hi : I.Monic) (ht : I.natDegree < t)
    (hd : D ∈ profiles m t) (hx : x ∈ slots D) : IsCoprime I (slotProduct x) := by
  apply IsCoprime.symm
  refine IsCoprime.prod_left fun i _ => ?_
  obtain ⟨_,hp,he⟩ := mem_slots.mp hx i
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hl := natDegree_le_of_dvd h hi.ne_zero
  rw [he] at hl
  exact ht.not_ge ((Nat.le_mul_of_pos_left t (by positivity : 0 < 4*(m+1))).trans
    ((slot_lengths hd i).1.trans hl))

theorem invert_digits (hc : IsCoprime I X) (u : BoxData I j) :
    ∃ v : BoxData I j, digits I j X * v = u := by
  obtain ⟨a,ha⟩ := (GoldbachDesk.Hayes.coprimeIffResidueUnit I X).mp hc
  refine ⟨((a⁻¹).val*u.1,(high j X)⁻¹*u.2),Prod.ext ?_ ?_⟩
  · change AdjoinRoot.mk I X * ((a⁻¹).val*u.1) = u.1
    rw [← ha,← mul_assoc,Units.mul_inv,one_mul]
  · change high j X * ((high j X)⁻¹*u.2) = u.2
    simp

theorem residual_choices (hq : 5 ≤ 𝓺) (hi : I.Monic) (hx : X.Monic)
    (hc : IsCoprime I X) (u : BoxData I j) (hd : 2*(j+I.natDegree)+2 ≤ d) :
    𝓺^d ≤ 2*𝓺^(j+I.natDegree) *
      ((residual I d).filter fun R => digits I j (X*R) = u).card := by
  obtain ⟨v,hv⟩ := invert_digits hc u
  let s := d-(j+I.natDegree)
  have hs : j+I.natDegree+s=d := by unfold s;omega
  have ht := residual_half hq hi hs (by omega) v
  have hsub : ((box d v).filter (· ∈ residual I d)) ⊆
      ((residual I d).filter fun R => digits I j (X*R) = u) := by
    intro R hR
    obtain ⟨hr,h⟩ := mem_filter.mp hR
    obtain ⟨hm,he⟩ := mem_box.mp hr
    exact mem_filter.mpr ⟨h,by rw [digits_mul hx hm.1,he,hv]⟩
  calc
    _ = 𝓺^(j+I.natDegree)*𝓺^s := by rw [← pow_add,hs]
    _ ≤ _ := by
      rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

theorem draws_count (hf : Fit m t n) (u : BoxData I j) :
    ((draws I m t n).filter fun R => digits I j R = u).card =
      ∑ D ∈ profiles m t, ∑ x ∈ slots D,
        ((residual I (rest n D)).filter fun R => digits I j (slotProduct x*R)=u).card := by
  rw [card_eq_sum_ones,sum_filter,draws,sample,sum_biUnion (sample_disjoint hf (residual_pool I))]
  refine sum_congr rfl fun D hd => ?_
  rw [package,sum_image (package_inj hf (residual_pool I) hd),sum_product,sum_comm]
  exact sum_congr rfl fun _ _ => by rw [card_eq_sum_ones,sum_filter]

theorem draws_density (hq : 5 ≤ 𝓺) (hi : I.Monic) (hf : Fit m t n)
    (u : BoxData I j) (ht : 2*(j+I.natDegree)+2 ≤ t) :
    𝓺^n ≤ price m^m * (2*𝓺^(j+I.natDegree)) *
      ((draws I m t n).filter fun R => digits I j R = u).card := by
  rw [draws_count hf u,mul_assoc]
  refine (density hf).trans (Nat.mul_le_mul_left _ ?_)
  rw [sample_card hf residual_monics,mul_sum]
  refine sum_le_sum fun D hd => ?_
  rw [mul_comm (monics _).card,← smul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [card_monics]
  exact residual_choices hq hi (slot_degree hx).1
    (slot_avoids hi (by omega) hd hx) u (ht.trans (remainder hf hd).1)


def drawCost (m : ℕ) := 4*price m^m

theorem drawCost_pos (m : ℕ) : 0 < drawCost m := by unfold drawCost price;positivity

theorem inner_density (hq : 5 ≤ 𝓺) (hi : I.Monic) (hf : Fit m t n)
    (u : BoxData I j) (ht : 2*(j+I.natDegree)+2 ≤ t) (hb : B.Monic) (hr : rough y B)
    (hy : y ≤ n) (hcost : drawCost m * 𝓺^(j+I.natDegree) * B.natDegree ≤ 𝓺^y) :
    𝓺^n ≤ drawCost m * 𝓺^(j+I.natDegree) * (inner B m t n u).card := by
  let S := (draws I m t n).filter fun R => digits I j R = u
  have hs : S ⊆ monics n := (filter_subset _ _).trans (draw_sub I hf)
  have he : S.filter (IsCoprime B) = inner B m t n u := by
    ext R
    rw [inner,mem_filter]
    conv_rhs => rw [mem_filter,mem_outer]
    constructor
    · rintro ⟨hR,hb⟩
      exact ⟨⟨mem_monics.mp (hs hR),(mem_filter.mp hR).2,hb⟩,(mem_filter.mp hR).1⟩
    · rintro ⟨⟨_,h,hb⟩,hr⟩
      exact ⟨mem_filter.mpr ⟨hr,h⟩,hb⟩
  have h₁ := draws_density hq hi hf u ht
  have h₂ : S.card ≤ (inner B m t n u).card + B.natDegree*𝓺^(n-y) := by
    rw [← he]
    exact (card_filter_add_card_filter_not (s := S) (IsCoprime B)).ge.trans
      (Nat.add_le_add_left (nonunit_bound hb hr hs) _)
  let A := price m^m * (2*𝓺^(j+I.natDegree))
  have h₃ : 𝓺^n ≤ A * (inner B m t n u).card + A * (B.natDegree*𝓺^(n-y)) := by
    rw [← mul_add]
    exact h₁.trans (Nat.mul_le_mul_left A h₂)
  have ha : drawCost m * 𝓺^(j+I.natDegree)=2*A := by unfold drawCost A;ring
  have h₄ := Nat.mul_le_mul_right (𝓺^(n-y)) hcost
  rw [ha,mul_assoc 2,mul_assoc 2,mul_assoc A,← pow_add,Nat.add_sub_of_le hy] at h₄
  rw [ha,mul_assoc 2]
  omega

theorem rate_floor (hq : 5 ≤ 𝓺) (hi : I.Monic) (hf : Fit m t n)
    (u : BoxData I j) (ht : 2*(j+I.natDegree)+2 ≤ t) (hb : B.Monic) (hr : rough y B)
    (hy : y ≤ n) (hcost : drawCost m * 𝓺^(j+I.natDegree) * B.natDegree ≤ 𝓺^y) :
    1 ≤ (drawCost m : ℝ) * rate B m t n u := by
  have h := inner_density hq hi hf u ht hb hr hy hcost
  have ht' : t ≤ n := by
    have h₀ := hf.floor
    exact (Nat.le_mul_of_pos_left _ (by unfold blockSize;positivity)).trans h₀
  have hu : 𝓺^(j+I.natDegree) * (outer B n u).card ≤ 𝓺^n := by
    have hh := card_le_card (show outer B n u ⊆ box n u from filter_subset _ _)
    rw [box_card hi (by omega)] at hh
    refine (Nat.mul_le_mul_left _ hh).trans_eq ?_
    rw [← pow_add,show j+I.natDegree+(n-j-I.natDegree)=n by omega]
  have hp : 0 < (outer B n u).card := by
    by_contra! h₀
    have hi' := Nat.eq_zero_of_le_zero ((card_le_card (inner_sub B m t n u)).trans h₀)
    rw [hi',mul_zero] at h
    exact (not_le.mpr (by positivity)) h
  rw [rate,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp),one_mul]
  have he := hu.trans h
  rw [mul_comm (drawCost m),mul_assoc] at he
  exact_mod_cast Nat.le_of_mul_le_mul_left he (by positivity)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Sum the second moment over auxiliary labels before choosing the
label dictated by a left factor. Split the resulting energy by
the residue of the product at B.
-/

open Windows

variable {B M X Y Z K : Poly} {b w h k l e G m t j x n a U c r τ : ℕ}
    {u : BoxData (M^𝓹) j} {A : Family b e}

def labels (I : Poly) (j n : ℕ) := (monics n).image (digits I j)

theorem label_count {I : Poly} (hi : I.Monic) (j n : ℕ) :
    (labels I j n).card ≤ 𝓺^(j+I.natDegree) := by
  let _ : Finite (BoxData I j) :=
    (Nat.card_pos_iff.mp (by rw [digits_card hi];positivity)).2
  rw [← digits_card hi]
  let _ := Fintype.ofFinite (BoxData I j)
  rw [Nat.card_eq_fintype_card]
  exact card_le_univ _

abbrev ErrorTable := Poly → Poly → Poly → ℝ

def combined (M : Poly) (j x n k l G m t : ℕ) : ErrorTable :=
  fun B X Y => ∑ u ∈ labels (M^𝓹) j n,
    ‖discrepancySum B M k l (weights M x n k l G m t u) X Y‖^2

def onKey (B : Poly) (z : AdjoinRoot B) (E : ErrorTable) (X Y : Poly) :=
  if AdjoinRoot.mk B (X*Y) = z then E B X Y else 0

def keyMass (A : Family b e) (w h : ℕ) (E : ErrorTable) (B : Poly) (z : AdjoinRoot B) :=
  ∑ p ∈ A.sets B, ∑ X ∈ monicJet B p w, ∑ Y ∈ monicJet B (A.other B p) h,
    onKey B z E X Y

def allMass (A : Family b e) (w h : ℕ) (E : ErrorTable) :=
  ∑ B ∈ A.mods, ∑ p ∈ A.sets B, ∑ X ∈ monicJet B p w, ∑ Y ∈ monicJet B (A.other B p) h,
    E B X Y

theorem combined_nonneg (M : Poly) (j x n k l G m t : ℕ) (B X Y : Poly) :
    0 ≤ combined M j x n k l G m t B X Y := sum_nonneg fun _ _ => sq_nonneg _

theorem onKey_nonneg {E : ErrorTable} (he : ∀ B X Y, 0 ≤ E B X Y)
    (B : Poly) (z : AdjoinRoot B) (X Y : Poly) : 0 ≤ onKey B z E X Y := by
  unfold onKey;split
  · exact he _ _ _
  exact le_rfl

theorem keys_cost {E : ErrorTable} (he : ∀ B X Y, 0 ≤ E B X Y)
    (A : Family b e) (w h : ℕ) (B : Poly) (S : Finset (AdjoinRoot B)) :
    (∑ z ∈ S, keyMass A w h E B z) ≤
      ∑ p ∈ A.sets B, ∑ X ∈ monicJet B p w, ∑ Y ∈ monicJet B (A.other B p) h,
        E B X Y := by
  unfold keyMass
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun Y _ => ?_
  simp only [onKey,sum_ite_eq]
  split
  · exact le_rfl
  exact he _ _ _

theorem all_moment (p : Budget M b w h k a l m t e U G τ)
    (hm : M.Monic) (hf : Fit c r (b+h)) (hp : samplePrice c r (b+h) ^ 2 ≤ 𝓺^U)
    (hj : j+b+𝓹*M.natDegree+k=h) (hd : divisorBound (b+w) U)
    (A : Family b e) :
    allMass A w h (combined M j (b+w) (b+h) k l G c r) * (𝓺:ℝ)^τ ≤
      (𝓺:ℝ)^(massExp b w h k+j+(M^𝓹).natDegree) := by
  have hv := sum_le_sum (s := labels (M^𝓹) j (b+h)) (fun u _ =>
    weighted_moment p hm hf hp hj hd A u)
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hv
  refine le_trans (le_of_eq ?_) (hv.trans ?_)
  · congr 1
    unfold allMass combined totalEnergy localEnergy
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_comm
  rw [add_assoc,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast label_count (hm.pow _) j (b+h))
    (by positivity)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Every translate in the fiber gives the same discrepancy. Charging
the square on the entire fiber recovers a factor of q^k.
-/

open Windows

variable {B M K X Y Z p v : Poly} {x n j k l G m t U a h y : ℕ}
    {u : BoxData (M^𝓹) j}

def rowMass (B v : Poly) (h : ℕ) (E : ErrorTable) (z : AdjoinRoot B) (X : Poly) :=
  ∑ Y ∈ monicJet B v h, onKey B z E X Y

theorem rowMass_nonneg {E : ErrorTable} (he : ∀ B X Y, 0 ≤ E B X Y)
    (B v : Poly) (h : ℕ) (z : AdjoinRoot B) (X : Poly) :
    0 ≤ rowMass B v h E z X := sum_nonneg fun _ _ => onKey_nonneg he _ _ _ _

theorem full_fiber (hp : Placed B M K X Y x k) (hb : B.Monic) (hm : M.Monic)
    (hx : monicAt x X) (hn : j+(B^2*M^𝓹).natDegree+k=n)
    (hy : Y ∈ outer B n u) (hl : B.natDegree+h=n) (hj : jet B v Y) (l G m t : ℕ) :
    (𝓺:ℝ)^k * ‖discrepancySum B M k l (weights M x n k l G m t u) X Y‖^2 ≤
      rowMass B v h (combined M j x n k l G m t) (AdjoinRoot.mk B K) X := by
  let S := (vectors k).image (fun z => Y+jump B M z)
  have hsub : S ⊆ monicJet B v h := by
    intro y hy'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
    have h := (mem_outer.mp (jump_outer hb hm hn hy hz)).1
    rw [mem_monicJet,hl,jump,mul_assoc]
    exact ⟨by rw [← mul_assoc];exact h,hj.add (jet_square_multiple _ _ _)⟩
  have hin : Set.InjOn (fun z => Y+jump B M z) ↑(vectors k) :=
    fun _ _ _ _ he => mul_left_cancel₀ ((hb.pow 2).mul (hm.pow 𝓹)).ne_zero (add_left_cancel he)
  unfold rowMass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => onKey_nonneg (combined_nonneg M j x n k l G m t) _ _ _ _))
  unfold S
  rw [sum_image hin,← Nat.cast_pow,← card_vectors,← nsmul_eq_mul,
    ← sum_const]
  have hu : u ∈ labels (M^𝓹) j n := mem_image.mpr
    ⟨Y,outer_sub B n u hy,(mem_outer.mp hy).2.1⟩
  refine sum_le_sum fun z hz => ?_
  rw [onKey,ite_eq_left (hp.shift hb hm hx hz).key,combined,← discrepancy_shift B M X Y l _ hz]
  exact single_le_sum (f := fun u => ‖discrepancySum B M k l
    (weights M x n k l G m t u) X (Y+jump B M z)‖^2) (fun _ _ => sq_nonneg _) hu

theorem square_error {C Q R L S F E : ℝ} (hc : 0 ≤ C) (hq : 0 ≤ Q)
    (hr : 1 ≤ C*R) (hs : Q*R ≤ S*L+F) (he : Q*F^2 ≤ E) :
    Q^3 ≤ 2*C*(Q^2*L)*S + C^2*E := by
  have h : Q ≤ C*(S*L+F) := by
    calc
      _ ≤ Q*(C*R) := le_mul_of_one_le_right hq hr
      _ = C*(Q*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hc
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Q^2 by positivity)
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg C)
  have ht := mul_nonneg hq (sq_nonneg (Q-C*F))
  linarith only [h',he',ht]

theorem Dimensions.hit_cost (d : Dimensions M j x n k l G m t U)
    (hb : B.Monic) (hs : Squarefree B) (hr : rough y B)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hl : B.natDegree+h=n)
    (ht : 2*(j+(M^𝓹).natDegree)+2 ≤ t) (hy : y ≤ n)
    (hcost : drawCost m * 𝓺^(j+(M^𝓹).natDegree) * B.natDegree ≤ 𝓺^y)
    (hd : Critical.dual B 0 v) (hc : Center B (x+n) K)
    (hx : monicAt x X) (hj : jet B p X) (he : IsCoprime B X) (hi : IsCoprime M X)
    (hX : Squarefree X) (ha : smoothAt a X) (hcap : cap m t ≤ a) :
    (𝓺:ℝ)^(3*k) ≤
      2*(drawCost m:ℝ)*(𝓺:ℝ)^(2*k+l) * ((products B M K (x+n) j a).filter (X ∣ ·)).card +
      (drawCost m:ℝ)^2 *
        rowMass B (v-p) h (combined M j x n k l G m t) (AdjoinRoot.mk B K) X := by
  obtain ⟨Y,hp,hY⟩ := place_center hb d.monic hn hc hx he hi
  have h₀ := hp.jet hb hs hd hc.valid he hj
  have h₁ := rate_floor (d.prime.trans char_le_order) (d.monic.pow _) d.fit
    (digits (M^𝓹) j Y) ht hb hr hy hcost
  have h₂ := d.error hp hb hc.valid hx hX hn hY
  have h₃ := full_fiber hp hb d.monic hx hn hY hl h₀ l G m t
  have h₄ := count_products hp hb d.monic hn hc hx he ha d.fit hcap
  rw [mul_comm 3,pow_mul,pow_add,mul_comm 2 k,pow_mul]
  refine (square_error (by positivity) (by positivity) h₁ h₂ h₃).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast h₄)
    (by positivity)) _

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
A split at a fixed degree. Failure of the marked-product lower
bound forces a large contribution in the residue of the center.
-/
open Windows

variable {B M K X : Poly} {b w h k l G e j m t t' U y a r : ℕ} {A : Family b e}

structure Level (M : Poly) (b w h k l G e j m t t' U y a : ℕ) : Prop where
  dim : Dimensions M j (b+w) (b+h) k l G m t' U
  step : j+b+𝓹*M.natDegree+k=h
  lengths : l ≤ k
  extra : 2*(j+(M^𝓹).natDegree)+2 ≤ t'
  room : y ≤ b+h
  bill : drawCost m * 𝓺^(j+(M^𝓹).natDegree) * b ≤ 𝓺^y
  fit : Fit m t (b+w)
  away : M.natDegree < t
  balance : y ≤ e
  broad : y ≤ w
  left : 2*leftPrice m t * leftLoss b y ≤ 𝓺^y
  leftCap : cap m t ≤ a
  rightCap : cap m t' ≤ a

def markFee (m t : ℕ) := 8*leftPrice m t*drawCost m
def badFee (m t : ℕ) := 4*leftPrice m t*drawCost m^2

theorem level_sum (A : Family b e) (B : Poly) (w h m t : ℕ) (z : AdjoinRoot B)
    {E : ErrorTable} (he : ∀ B X Y, 0 ≤ E B X Y)
    {H : Poly → ℝ} {L R : ℝ} (hr : 0 ≤ R)
    (hh : ∀ X ∈ selected A B w m t, ∀ p ∈ A.sets B, jet B p X →
      L ≤ H X + R * rowMass B (A.other B p) h E z X) (hb : B ∈ A.mods)
    (hf : Fit m t (b+w)) :
    ((selected A B w m t).card:ℝ)*L ≤
      (∑ X ∈ selected A B w m t, H X) + R * keyMass A w h E B z := by
  let S := selected A B w m t
  have hS (X) (hx : X ∈ S) := (mem_filter.mp hx).2
  choose! g hg hj using hS
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum fun X hx => hh X hx _ (hg X hx) (hj X hx)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hr)
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_le_sum fun p _ => ?_
  have hs : (S.filter fun X => g X = p) ⊆ monicJet B p w := by
    intro X hX
    obtain ⟨hx,rfl⟩ := mem_filter.mp hX
    rw [mem_monicJet,(A.monic hb).2]
    exact ⟨(sample_property hf residual_primes (mem_filter.mp (mem_filter.mp hx).1).1).1,hj X hx⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := rowMass B (A.other B p) h E z)
    hs (fun _ _ _ => rowMass_nonneg he _ _ _ _ _))
  exact (sum_congr rfl fun X hx => by rw [(mem_filter.mp hx).2]).le

variable (q : Level M b w h k l G e j m t t' U y a)

include q in
theorem Level.mark (p : Complete A y) (hb : B ∈ A.mods)
    (hc : Center B (b+w+(b+h)) K) (hr : r < t) :
    ((selected A B w m t).card:ℝ)*(𝓺:ℝ)^(3*k) ≤
      2*(drawCost m:ℝ)*(𝓺:ℝ)^(2*k+l) *
        markCount r (b+w) (products B M K (b+w+(b+h)) j a) +
      (drawCost m:ℝ)^2 *
        keyMass A w h (combined M j (b+w) (b+h) k l G m t') B (AdjoinRoot.mk B K) := by
  let T := products B M K (b+w+(b+h)) j a
  have hB := A.monic hb
  have hv := level_sum A B w h m t (AdjoinRoot.mk B K)
    (combined_nonneg M j (b+w) (b+h) k l G m t')
    (H := fun X => 2*(drawCost m:ℝ)*(𝓺:ℝ)^(2*k+l)*((T.filter (X ∣ ·)).card:ℝ))
    (L := (𝓺:ℝ)^(3*k)) (sq_nonneg (drawCost m:ℝ))
  have ht (X) (hx : X ∈ selected A B w m t) := selected_spec q.fit q.dim.monic q.away hx
  have hr' := mark_transpose (T := T) (S := selected A B w m t) r (b+w) (products_sub ..)
    (fun X hx => ⟨(ht X hx).1,(ht X hx).2.2.2.2.2 r hr⟩)
  refine (hv ?_ hb q.fit).trans ?_
  · intro X hx u _ hj
    obtain ⟨hx',hs,he,hi,ha,_⟩ := ht X hx
    exact q.dim.hit_cost hB.1 (A.free B hb) (p.rough hb)
      (shift_length hB q.dim.monic q.step) (by rw [hB.2]) q.extra q.room
      (by rw [hB.2];exact q.bill) (A.matchAt B hb) hc hx' hj he hi hs
      (ha.mono q.leftCap) q.rightCap
  · rw [← mul_sum,← Nat.cast_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hr') (by positivity)) le_rfl


def scarce (B M : Poly) (N j a r x k l m t : ℕ) :=
  ((monics N).filter fun K => Center B N K ∧
    markFee m t * markCount r x (products B M K N j a) < 𝓺^(x+k-l)).image (AdjoinRoot.mk B)

theorem scarce_cost {x k l m t S T : ℕ} {E : ℝ}
    (hl : l ≤ k) (hS : 𝓺^x ≤ 2*leftPrice m t*S) (hT : markFee m t*T < 𝓺^(x+k-l))
    (h : (S:ℝ)*(𝓺:ℝ)^(3*k) ≤ 2*(drawCost m:ℝ)*(𝓺:ℝ)^(2*k+l)*T+(drawCost m:ℝ)^2*E) :
    (𝓺:ℝ)^(x+3*k) ≤ (badFee m t:ℝ)*E := by
  have hs : (𝓺:ℝ)^x ≤ 2*(leftPrice m t:ℝ)*S := by exact_mod_cast hS
  have ht : (markFee m t:ℝ)*T < (𝓺:ℝ)^(x+k-l) := by exact_mod_cast hT
  have h₁ := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^(3*k))
  have h₂ := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4*(leftPrice m t:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right ht.le
    (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^(2*k+l))
  rw [← pow_add,show x+k-l+(2*k+l)=x+3*k by omega,markFee] at h₃
  rw [← pow_add] at h₁
  unfold badFee
  push_cast at h₃ ⊢
  linarith only [h₁,h₂,h₃]

include q in
theorem Level.scarce_charge (p : Complete A y) (hb : B ∈ A.mods)
    (hr : r < t) {z : AdjoinRoot B}
    (hz : z ∈ scarce B M (b+w+(b+h)) j a r (b+w) k l m t) :
    (𝓺:ℝ)^(b+w+3*k) ≤ (badFee m t:ℝ) *
      keyMass A w h (combined M j (b+w) (b+h) k l G m t') B z := by
  obtain ⟨K,hk,rfl⟩ := mem_image.mp hz
  obtain ⟨_,hc,ht⟩ := mem_filter.mp hk
  exact scarce_cost q.lengths (p.left_lower hb q.fit q.balance q.broad q.left) ht
    (q.mark p hb hc hr)

def totalKeys (S : Finset Poly) (D : (B : Poly) → Finset (AdjoinRoot B)) :=
  ∑ B ∈ S, (D B).card

include q in
theorem Level.scarce_bound (p : Complete A y) (hr : r < t)
    {d m₁ t₁ τ : ℕ} (p' : Budget M b w h k d l m₁ t₁ e U G τ)
    (hd : divisorBound (b+w) U) :
    totalKeys (moduli b y) (fun B => scarce B M (b+w+(b+h)) j a r (b+w) k l m t) *
      𝓺^τ ≤ badFee m t * 𝓺^(2*b+2*(j+(M^𝓹).natDegree)) := by
  let D (B : Poly) := scarce B M (b+w+(b+h)) j a r (b+w) k l m t
  let E := combined M j (b+w) (b+h) k l G m t'
  have he := combined_nonneg M j (b+w) (b+h) k l G m t'
  have hbnd : (totalKeys A.mods D:ℝ) * (𝓺:ℝ)^(b+w+3*k) ≤
      (badFee m t:ℝ) * allMass A w h E := by
    rw [totalKeys,Nat.cast_sum,sum_mul,allMass,mul_sum]
    refine sum_le_sum fun B hb => ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun z hz => q.scarce_charge p hb hr hz).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (keys_cost he A w _ B (D B)) (by positivity)
  have h' := all_moment p' q.dim.monic q.dim.fit q.dim.fee q.step hd A
  have h₀ := (mul_le_mul_of_nonneg_right hbnd (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^τ))
  rw [mul_assoc (badFee m t:ℝ),mul_right_comm _ ((𝓺:ℝ)^(b+w+3*k))] at h₀
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hj := q.step
  have h₂ : massExp b w h k+j+(M^𝓹).natDegree =
      (2*b+2*(j+(M^𝓹).natDegree))+(b+w+3*k) := by
    simp only [natDegree_pow]
    unfold massExp
    omega
  rw [h₂,pow_add _ (2*b+2*(j+(M^𝓹).natDegree)),← mul_assoc,p.all] at h₁
  exact_mod_cast le_of_mul_le_mul_right h₁ (by positivity)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Averaging the available factor lengths removes the loss incurred
by the left residual prime. Use a single list of exceptional residues
for all centers with the same degree, including all the auxiliary
residue and leading coefficient choices.
-/
open Windows

variable {B M K : Poly} {N j d b y a U m r l τ x W P : ℕ} {L : Finset ℕ}

/-- The parameter d below counts the free digits of the short
difference after removing the modulus B² I and the prescribed top. -/
def insufficient (B M : Poly) (N j a d l W P : ℕ) :=
  ((monics N).filter fun K => Center B N K ∧
    P*(products B M K N j a).card < W*𝓺^(d-l)).image (AdjoinRoot.mk B)

theorem sufficient {K : Poly} (hc : Center B N K)
    (hz : AdjoinRoot.mk B K ∉ insufficient B M N j a d l W P) :
    W*𝓺^(d-l) ≤ P*(products B M K N j a).card := by
  exact le_of_not_gt fun h => hz (mem_image.mpr ⟨K,mem_filter.mpr
    ⟨mem_monics.mpr hc.size,hc,h⟩,rfl⟩)

theorem insufficient_sub (B M : Poly) (hL : 0 < L.card) (h : W * (markFee m N * 2^(N/(r+1))) ≤ L.card*P)
    (hx : ∀ x ∈ L, x ≤ d) (j a l : ℕ) :
    insufficient B M N j a d l W P ⊆
      L.biUnion fun x => scarce B M N j a r x (d-x) l m N := by
  intro z hz
  obtain ⟨K,hK,rfl⟩ := mem_image.mp hz
  obtain ⟨hm,hc,ht⟩ := mem_filter.mp hK
  let T := products B M K N j a
  by_contra hn
  have hg (x) (hx' : x ∈ L) : 𝓺^(d-l) ≤ markFee m N * markCount r x T := by
    by_contra! hh
    apply hn
    exact mem_biUnion.mpr ⟨x,hx',mem_image.mpr ⟨K,mem_filter.mpr ⟨hm,hc,by
      rw [Nat.add_sub_of_le (hx x hx')];exact hh⟩,rfl⟩⟩
  have hb := mark_budget r (products_sub B M K N j a) (L := L) id (Set.injOn_id _)
  have h₀ := sum_le_sum hg
  rw [sum_const,smul_eq_mul,← mul_sum] at h₀
  have h₁ : L.card*(W*𝓺^(d-l)) ≤ L.card*(P*T.card) := by
    calc
      _ = W*(L.card*𝓺^(d-l)) := by ring
      _ ≤ W*(markFee m N * (T.card * 2^(N/(r+1)))) :=
        Nat.mul_le_mul_left _ (h₀.trans (Nat.mul_le_mul_left _ hb))
      _ = W*(markFee m N*2^(N/(r+1))) * T.card := by ring
      _ ≤ _ := by rw [← mul_assoc L.card P];exact Nat.mul_le_mul_right _ h
  exact ht.not_ge (Nat.le_of_mul_le_mul_left h₁ hL)

structure Splits (M : Poly) (N j b y a d l m r τ : ℕ) (L : Finset ℕ) : Prop where
  length : ∀ x ∈ L, x ≤ d
  each : ∀ x ∈ L, ∃ w h G e t t' U g f i,
    b+w=x ∧ x+(b+h)=N ∧ r<t ∧ t ≤ N ∧
    Level M b w h (d-x) l G e j m t t' U y a ∧
    Budget M b w h (d-x) g l f i e U G τ ∧ divisorBound x U

theorem Splits.one (s : Splits M N j b y a d l m r τ L) (hx : x ∈ L) :
    totalKeys (moduli b y) (fun B => scarce B M N j a r x (d-x) l m N) *
      𝓺^τ ≤ badFee m N * 𝓺^(2*b+2*(j+(M^𝓹).natDegree)) := by
  obtain ⟨w,h,G,e,t,t',U,g,f,i,rfl,rfl,hr,ht,q,p,hd⟩ := s.each x hx
  obtain ⟨A,hA⟩ := complete_family b e y
  have hh := q.scarce_bound hA hr p hd
  have hl : leftPrice m t ≤ leftPrice m (b+w+(b+h)) := Nat.mul_le_mul_left _ ht
  refine le_trans ?_ (hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 4 hl))))
  refine Nat.mul_le_mul_right _ (sum_le_sum fun B _ => card_le_card ?_)
  intro z hz
  obtain ⟨K,hK,rfl⟩ := mem_image.mp hz
  obtain ⟨hK,hc,hv⟩ := mem_filter.mp hK
  exact mem_image.mpr ⟨K,mem_filter.mpr ⟨hK,hc,lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hl))) hv⟩,rfl⟩

theorem Splits.total (s : Splits M N j b y a d l m r τ L) (hl : 0 < L.card)
    (h : W * (markFee m N * 2^(N/(r+1))) ≤ L.card*P) :
    totalKeys (moduli b y) (fun B => insufficient B M N j a d l W P) * 𝓺^τ ≤
      L.card * (badFee m N * 𝓺^(2*b+2*(j+(M^𝓹).natDegree))) := by
  have he := sum_le_sum fun x hx => s.one (x := x) hx
  rw [sum_const,smul_eq_mul,← sum_mul] at he
  refine le_trans ?_ he
  unfold totalKeys
  rw [sum_comm (s := L)]
  exact Nat.mul_le_mul_right _ (sum_le_sum fun B _ =>
    (card_le_card (insufficient_sub B M hl h s.length j a l)).trans card_biUnion_le)


theorem length_fee {C d : ℕ} (hn : N ≤ C*d) (hl : 0 < Cost.markSize (Cost.arity C) d)
    (hw : 16*W ≤ L.card) :
    W * (markFee (Cost.arity C) N * 2^(N/(Cost.markSize (Cost.arity C) d-1+1))) ≤
      L.card*(Cost.marginalPrice C*N) := by
  let k := Cost.arity C
  have hb := Cost.mult_budget hn hl
  have ht : markFee k N ≤ 16*(Cost.markedPrice k*N) := by
    unfold markFee drawCost leftPrice Cost.markedPrice
    nlinarith only [Nat.zero_le (price k^(k+1)*price k^k*N)]
  calc
    _ ≤ W * (16*(Cost.markedPrice k*N)*2^(2*𝓹*C*blockSize k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (Nat.pow_le_pow_right (by decide) hb))
    _ = 16*W*(Cost.marginalPrice C*N) := by unfold Cost.marginalPrice k;ring
    _ ≤ _ := Nat.mul_le_mul_right _ hw

theorem Splits.small (s : Splits M N j b y a d l m r τ L)
    (hl : 0 < L.card) (h : W*(markFee m N * 2^(N/(r+1))) ≤ L.card*P)
    (hT : L.card * badFee m N ≤ 𝓺^U) :
    totalKeys (moduli b y) (fun B => insufficient B M N j a d l W P) * 𝓺^τ ≤
      𝓺^(2*b+2*(j+(M^𝓹).natDegree)+U) := by
  refine (s.total hl h).trans ?_
  rw [← mul_assoc,pow_add 𝓺 _ U,mul_comm _ (𝓺^U)]
  exact Nat.mul_le_mul_right _ hT

end
end OddGoldbach.Critical.Wide

end
