import Mathlib
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part1Base

-- Adapted from the local OGP14 sieve reductions 9249, 3951 and 2216.
section
-- Special
open WeierstrassCurve Affine FiniteLevel SieveIndex
open scoped Classical
noncomputable section
namespace Tail
variable {p : ℕ} [hp : Fact p.Prime] {W : WeierstrassCurve ℤ}
def bad (x : ℚ) := x.num.natAbs.primeFactors

structure Good (x : ℚ) (z : ZMod p) : Prop where
  den : (x.den : ZMod p) ≠ 0
  cast : (x : ZMod p) = z

variable {a b : ℚ} {u v : ZMod p}

lemma Good.int (n : ℤ) : Good (n : ℚ) (n : ZMod p) := by constructor <;> simp

lemma Good.add (h : Good a u) (k : Good b v) : Good (a+b) (u+v) := by
  refine ⟨?_, by rw [Rat.cast_add_of_ne_zero h.den k.den,h.cast,k.cast]⟩
  simp only [ne_eq, ZMod.natCast_eq_zero_iff] at *
  intro hd
  rcases hp.out.dvd_mul.mp (hd.trans (Rat.add_den_dvd a b)) with e|e
  · exact h.den ((ZMod.natCast_eq_zero_iff ..).mpr e)
  · exact k.den ((ZMod.natCast_eq_zero_iff ..).mpr e)

lemma Good.mul (h : Good a u) (k : Good b v) : Good (a*b) (u*v) := by
  refine ⟨?_, by rw [Rat.cast_mul_of_ne_zero h.den k.den,h.cast,k.cast]⟩
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  intro hd
  rcases hp.out.dvd_mul.mp (hd.trans (Rat.mul_den_dvd a b)) with e|e
  · exact h.den ((ZMod.natCast_eq_zero_iff ..).mpr e)
  · exact k.den ((ZMod.natCast_eq_zero_iff ..).mpr e)

lemma Good.neg (h : Good a u) : Good (-a) (-u) := by
  exact ⟨by simpa using h.den,by simp [h.cast]⟩

lemma Good.sub (h : Good a u) (k : Good b v) : Good (a-b) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma num (e : a ≠ 0) (t : p ∉ bad a) : (a.num : ZMod p) ≠ 0 := by
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro d
  apply t
  exact Nat.mem_primeFactors.mpr ⟨hp.out,by simpa using Int.natAbs_dvd_natAbs.mpr d,
    by simpa using Rat.num_ne_zero.mpr e⟩

lemma Good.div (h : Good a u) (k : Good b v) (e : b ≠ 0) (t : p ∉ bad b) :
    Good (a/b) (u/v) := by
  refine ⟨?_,by rw [Rat.cast_div_of_ne_zero h.den (num e t),h.cast,k.cast]⟩
  have hd : ((b⁻¹).den : ZMod p) ≠ 0 := by
    rw [Rat.den_inv,ite_eq_right (Rat.num_ne_zero.mpr e),ne_eq,ZMod.natCast_eq_zero_iff]
    intro d
    exact t (Nat.mem_primeFactors.mpr ⟨hp.out,d,by simpa using Rat.num_ne_zero.mpr e⟩)
  rw [div_eq_mul_inv]
  exact (h.mul (show Good b⁻¹ (↑(b⁻¹) : ZMod p) from ⟨hd,rfl⟩)).den

lemma Good.ne (h : Good a u) (k : Good b v) (e : a ≠ b) (t : p ∉ bad (a-b)) :
    u ≠ v := by
  apply sub_ne_zero.mp
  rw [← (h.sub k).cast, Rat.cast_def]
  exact div_ne_zero (num (sub_ne_zero.mpr e) t) (h.sub k).den

lemma Good.ny (h : Good a u) (k : Good b v) :
    Good ((Curve W).negY a b) ((red W p).negY u v) :=
  (k.neg.sub ((Good.int W.a₁).mul h)).sub (Good.int W.a₃)

inductive Links (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    (Curve W).Point → Pt W p → Prop where
  | zero : Links W p 0 0
  | pt {x y : ℚ} {z w : ZMod p} {h : (Curve W).Nonsingular x y}
      {k : (red W p).Nonsingular z w} (hx : Good x z) (hy : Good y w) :
      Links W p (.some x y h) (.some z w k)

variable {A B : (Curve W).Point} {U V : Pt W p}
lemma Links.neg (h : Links W p A U) : Links W p (-A) (-U) := by
  cases h with
  | zero => simpa using (Links.zero (W := W) (p := p))
  | pt hx hy => rw [Point.neg_some,Point.neg_some]; exact .pt hx (hx.ny hy)

lemma Links.eq (h : Links W p A U) (hu : U = 0) : A = 0 := by
  cases h with
  | zero => rfl
  | pt hx hy => exact (Point.some_ne_zero _ hu).elim

def tanBad (A : (Curve W).Point) := bad (py A - (Curve W).negY (px A) (py A))

set_option maxHeartbeats 800000 in
lemma Links.add (h : Links W p A U) (k : Links W p B V)
    (t : p ∉ tanBad A) (d : p ∉ bad (px A - px B)) : Links W p (A+B) (U+V) := by
  cases h with
  | zero => simpa using k
  | @pt x y z w hx hz h1 h2 =>
    cases k with
    | zero => simpa using (Links.pt (h := hx) (k := hz) h1 h2)
    | @pt a b c e ha hc k1 k2 =>
      change p ∉ bad (x-a) at d
      change p ∉ bad (y - (Curve W).negY x y) at t
      by_cases opp : x = a ∧ y = (Curve W).negY a b
      · have ez : z = c := by rw [← h1.cast, ← k1.cast, opp.1]
        have ew : w = (red W p).negY c e := by rw [← h2.cast, opp.2, (k1.ny (W := W) k2).cast]
        rw [Point.add_of_Y_eq opp.1 opp.2, Point.add_of_Y_eq ez ew]
        exact .zero
      have both : (¬ (z = c ∧ w = (red W p).negY c e)) ∧
          Good ((Curve W).slope x a y b) ((red W p).slope z c w e) := by
        by_cases eq : x = a
        · have eq' := (Y_eq_of_X_eq hx.1 ha.1 eq).resolve_right (fun hy => opp ⟨eq,hy⟩)
          subst a; subst b
          have ez := h1.cast.symm.trans k1.cast
          have ew := h2.cast.symm.trans k2.cast
          subst c; subst e
          have ny : y ≠ (Curve W).negY x y := fun hy => opp ⟨rfl,hy⟩
          have kn := h1.ny (W := W) h2
          have nw := h2.ne kn ny t
          refine ⟨fun H => nw H.2,?_⟩
          simp only [Affine.slope, ite_true, ite_eq_right ny, ite_eq_right nw, sq]
          have g3 : Good 3 (3 : ZMod p) := by simpa using (Good.int (p := p) 3)
          have g2 : Good 2 (2 : ZMod p) := by simpa using (Good.int (p := p) 2)
          exact ((((g3.mul (h1.mul h1)).add ((g2.mul (Good.int W.a₂)).mul h1)).add
            (Good.int W.a₄)).sub ((Good.int W.a₁).mul h2)).div (h2.sub kn) (sub_ne_zero.mpr ny) t
        · have ne := h1.ne k1 eq d
          refine ⟨fun H => ne H.1,?_⟩
          simp only [Affine.slope,ite_eq_right eq,ite_eq_right ne]
          exact (h2.sub k2).div (h1.sub k1) (sub_ne_zero.mpr eq) d
      rw [Point.add_some opp, Point.add_some both.1]
      have s := both.2
      have ax := ((((s.mul s).add ((Good.int W.a₁).mul s)).sub (Good.int W.a₂)).sub h1).sub k1
      simp only [addY,negAddY,addX,sq]
      exact Links.pt ax (ax.ny (((s.mul (ax.sub h1)).add h2)))

def fixed (A : (Curve W).Point) := (px A).den.primeFactors ∪ tanBad A

lemma link_of_reduces (h : reduces A U) (t : p ∉ fixed A) : Links W p A U := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,hx,rfl,hd⟩
  · exact .zero
  rcases hd with ⟨hd,_⟩ | ⟨hd,he,h',rfl⟩
  · exact (t (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp.out,hd,x.den_ne_zero⟩))).elim
  · exact .pt ⟨by rwa [ne_eq,ZMod.natCast_eq_zero_iff],rfl⟩
      ⟨by rwa [ne_eq,ZMod.natCast_eq_zero_iff],rfl⟩
end Tail
end
end

section
-- Box
open WeierstrassCurve Affine FiniteLevel SieveIndex Finset
open scoped Classical
noncomputable section
namespace Tail
variable {p r : ℕ} [hp : Fact p.Prime] {W : WeierstrassCurve ℤ}
  (P : Fin r → (Curve W).Point) {Q : Fin r → Pt W p}

def box (r B : ℕ) := Fintype.piFinset (fun _ : Fin r => Icc (-(B : ℤ)) (B : ℤ))

lemma in_box {B : ℕ} {a : Fin r → ℤ} : a ∈ box r B ↔ ∀ i, (a i).natAbs ≤ B := by
  simp only [box,Fintype.mem_piFinset,mem_Icc]
  exact forall_congr' fun i => by omega

lemma size (r B : ℕ) : (box r B).card = (2*B+1)^r := by
  simp [box,Fintype.card_piFinset,Int.card_Icc,show ((B:ℤ)+1 + B).toNat = 2*B+1 by omega]

def forbidden (B : ℕ) : Finset ℕ :=
  univ.biUnion fun i => fixed (P i) ∪
    (box r B).biUnion fun a => bad (px (P i) - px (comb P a))

lemma comb_step {G : Type} [AddCommGroup G] (F : Fin r → G) (i : Fin r) (a : Fin r → ℤ) :
    comb F (Pi.single i (1:ℤ) + a) = F i + comb F a := by
  rw [map_add]
  congr 1
  simp [comb,Pi.single_apply,ite_smul]

def weight (a : Fin r → ℤ) := ∑ i, (a i).natAbs

lemma links_box {B : ℕ} (h : ∀ i, reduces (P i) (Q i)) (hp' : p ∉ forbidden P B)
    (a : Fin r → ℤ) (ha : ∀ i, (a i).natAbs ≤ B) :
    Links W p (comb P a) (comb Q a) := by
  induction a using WellFounded.induction (measure (weight (r := r))).wf with
  | h a ih =>
    have pos (b : Fin r → ℤ) (hb : ∀ i, (b i).natAbs ≤ B) (hw : weight b = weight a)
        (i : Fin r) (hi : 0 < b i) : Links W p (comb P b) (comb Q b) := by
      let c := b - Pi.single i (1:ℤ)
      have sub (j : Fin r) : (c j).natAbs ≤ (b j).natAbs := by
        by_cases e : j = i
        · subst j; simp [c]; omega
        · simp [c,e]
      have hc : ∀ j, (c j).natAbs ≤ B := fun j => (sub j).trans (hb j)
      have lt : weight c < weight a := by
        rw [← hw]
        exact sum_lt_sum (fun j _ => sub j) ⟨i,mem_univ _,by simp [c]; omega⟩
      have h0 : p ∉ fixed (P i) := fun e =>
        hp' (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ e⟩)
      have hd : p ∉ bad (px (P i) - px (comb P c)) := fun e =>
        hp' (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _
          (mem_biUnion.mpr ⟨c,in_box.mpr hc,e⟩)⟩)
      have s := (link_of_reduces (h i) h0).add (ih c lt hc) (fun e => h0 (mem_union_right _ e)) hd
      rw [← comb_step,← comb_step,show Pi.single i (1:ℤ) + c = b from add_sub_cancel _ _] at s
      exact s
    by_cases hz : a = 0
    · subst a; rw [map_zero,map_zero]; exact .zero
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! hall; exact hz (funext hall)
    rcases lt_or_gt_of_ne hi with hneg|hpos
    · have s := (pos (-a) (by simpa using ha) (by simp [weight]) i (by simp [hneg])).neg
      simpa using s
    exact pos a ha rfl i hpos

lemma box_card {B : ℕ} (h : ∀ i, reduces (P i) (Q i)) (hp' : p ∉ forbidden P B)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) :
    (B+1)^r ≤ Nat.card (comb Q).range := by
  let := ptFinite W p
  let f (a : Fin r → Fin (B+1)) : Fin r → ℤ := fun i => (a i).val
  have inj : Function.Injective (fun a => (comb Q).rangeRestrict (f a)) := by
    intro a b he
    have eq : comb Q (f a) = comb Q (f b) := congrArg Subtype.val he
    have t := links_box P h hp' (f a - f b) (fun i => by simp [f]; omega)
    have e := hind _ (t.eq (by rw [map_sub,eq,sub_self]))
    funext i
    apply Fin.ext
    specialize e i
    simp [f] at e
    omega
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ inj

lemma points_card (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Pt W p) ≤ 3*p := by
  let T (x : ZMod p) := {y : ZMod p | (red W p).Nonsingular x y}
  let y0 (x : ZMod p) : ZMod p := if h : (T x).Nonempty then h.choose else 0
  let f : Pt W p → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x,decide (y = y0 x))
  have aux {x y : ZMod p} (h : (red W p).Nonsingular x y) (e : y ≠ y0 x) :
      y = (red W p).negY x (y0 x) := by
    have hn : (T x).Nonempty := ⟨y,h⟩
    have hh : (red W p).Nonsingular x (y0 x) := by
      unfold y0
      rw [dite_eq_left hn]
      exact hn.choose_spec
    exact (Y_eq_of_X_eq h.1 hh.1 rfl).resolve_left e
  have inj : Function.Injective f := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) he <;> simp [f] at he ⊢
    obtain ⟨rfl,he⟩ := he
    refine ⟨rfl,?_⟩
    by_cases e : y = y0 x
    · exact e.trans (he.mp e).symm
    · exact (aux h e).trans (aux k (mt he.mpr e)).symm
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,Fintype.card_prod,
    ZMod.card,Fintype.card_bool] at h
  have := hp.out.pos
  omega
end Tail
end
end

section
-- Heights
open WeierstrassCurve Affine FiniteLevel SieveIndex Finset Height
open scoped Classical
noncomputable section
namespace Tail
variable {r : ℕ} {W : WeierstrassCurve ℤ}
lemma height_nn (A : (Curve W).Point) : 0 ≤ A.naiveHeight := by
  rw [Point.naiveHeight_eq_logHeight₁]
  positivity

lemma height_neg (A : (Curve W).Point) : (-A).naiveHeight = A.naiveHeight := by
  rw [Point.naiveHeight_eq_logHeight₁,Point.naiveHeight_eq_logHeight₁]
  cases A <;> rfl

lemma height_px (A : (Curve W).Point) : logHeight₁ (px A) ≤ A.naiveHeight := by
  rw [Point.naiveHeight_eq_logHeight₁]
  cases A with
  | zero => simp [px,Point.xRep]
  | some => exact le_rfl

variable [hW : (Curve W).IsElliptic]

include hW in
lemma height_n (A : (Curve W).Point) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n • A).naiveHeight ≤ C * (n:ℝ)^2 + (0 : (Curve W).Point).naiveHeight := by
  obtain ⟨D,hD⟩ := approx_parallelogram_law (Curve W)
  let C := A.naiveHeight + |D| + 1
  have h0 := height_nn A
  have h1 := height_nn (0 : (Curve W).Point)
  have h2 : 0 < C := by unfold C; positivity
  have step (n : ℕ) : ((n+1) • A).naiveHeight - (n • A).naiveHeight ≤ C * (2*n+1) := by
    induction n with
    | zero =>
      simp only [zero_add,one_smul,zero_nsmul,Nat.cast_zero,mul_zero,mul_one]
      unfold C; linarith [abs_nonneg D]
    | succ n ih =>
      have t := (abs_le.mp (hD ((n+1) • A) A)).2
      rw [← succ_nsmul, show (n+1) • A - A = n • A by rw [succ_nsmul,add_sub_cancel_right]] at t
      push_cast
      unfold C at *
      linarith [le_abs_self D,abs_nonneg D]
  refine ⟨C,h2,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [step n]

include hW in
lemma height_box (P : Fin r → (Curve W).Point) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ) (a : Fin r → ℤ), a ∈ box r B →
      (comb P a).naiveHeight ≤ C * ((B:ℝ)+1)^2 := by
  obtain ⟨D,hD⟩ := approx_parallelogram_law (Curve W)
  suffices aux : ∀ s : Finset (Fin r), ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ) (a : Fin r → ℤ),
      a ∈ box r B → (∑ i ∈ s, a i • P i).naiveHeight ≤ C * ((B:ℝ)+1)^2 from aux univ
  let H := (0 : (Curve W).Point).naiveHeight
  have hH : 0 ≤ H := height_nn _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨H+1,by positivity,fun B a _ => ?_⟩
    rw [sum_empty]
    exact le_trans (by exact le_add_of_nonneg_right zero_le_one : H ≤ H+1)
      (le_mul_of_one_le_right (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) B]))
  | @insert i s hi ih =>
    obtain ⟨K,hK,hk⟩ := ih
    obtain ⟨M,hM,hm⟩ := height_n (P i)
    refine ⟨2*(M+K)+2*H+|D|,by positivity,fun B a ha => ?_⟩
    rw [sum_insert hi]
    have ei : (a i • P i).naiveHeight = ((a i).natAbs • P i).naiveHeight := by
      cases a i with
      | ofNat n => simp
      | negSucc n =>
        change ((-((n+1:ℕ):ℤ)) • P i).naiveHeight = ((n+1:ℕ) • P i).naiveHeight
        rw [neg_smul,height_neg,natCast_zsmul]
    have e : ((a i).natAbs : ℝ) ≤ B := by exact_mod_cast in_box.mp ha i
    have t := hm (a i).natAbs
    rw [← ei] at t
    have t' := t.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (e.trans (le_add_of_nonneg_right zero_le_one)) 2) hM.le) H)
    have k := hk B a ha
    have u := (abs_le.mp (hD (a i • P i) (∑ j ∈ s, a j • P j))).2
    have v := height_nn (a i • P i - ∑ j ∈ s, a j • P j)
    have w : 1 ≤ ((B:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) B]
    have l := le_mul_of_one_le_right (show 0 ≤ 2*H+|D| by positivity) w
    dsimp only [H] at *
    linarith [le_abs_self D]

lemma bad_card (x : ℚ) : ((bad x).card : ℝ) * Real.log 2 ≤ logHeight₁ x := by
  by_cases h : x.num.natAbs = 0
  · simp only [bad,h,Nat.primeFactors_zero,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have ht (p : ℕ) (hp : p ∈ bad x) : 2 ≤ (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : ∀ p ∈ bad x, (p:ℝ) ≠ 0 := fun p hp => by linarith [ht p hp]
  calc
    _ = ∑ _p ∈ bad x, Real.log 2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ bad x, Real.log (p:ℝ) :=
      sum_le_sum fun p hp => Real.log_le_log (by norm_num) (ht p hp)
    _ = Real.log (∏ p ∈ bad x, (p:ℝ)) := (Real.log_prod hn).symm
    _ ≤ _ := by
      rw [Rat.logHeight₁_eq_log_max]
      refine Real.log_le_log (prod_pos fun p hp => by linarith [ht p hp]) ?_
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero h)
        (Nat.prod_primeFactors_dvd _)).trans (le_max_left _ _))
end Tail
end
end

section
-- Count
open WeierstrassCurve Affine FiniteLevel SieveIndex Finset Height SieveBalance Filter
open scoped Classical
noncomputable section
namespace Tail
variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

lemma union_bound {ι : Type} (s : Finset ι) (f : ι → Finset ℕ)
    (g : ι → ℝ) (h : ∀ i ∈ s, ((f i).card : ℝ) ≤ g i) :
    ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, g i := by
  have h' : ((s.biUnion f).card : ℝ) ≤ ↑(∑ i ∈ s, (f i).card) := Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at h'
  exact h'.trans (sum_le_sum h)

lemma size_bound [(Curve W).IsElliptic] :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ((forbidden P B).card : ℝ) ≤ C*((B:ℝ)+1)^(r+2) := by
  obtain ⟨K,hK,hk⟩ := height_box P
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let A := fun i => (totalWeight ℚ : ℝ) * Real.log 2 + logHeight₁ (px (P i))
  let D := fun i => (A i + K) / Real.log 2
  let C := fun i => ((fixed (P i)).card : ℝ) + 2^r * D i
  have a0 (i) : 0 ≤ A i := by unfold A; positivity
  have d0 (i) : 0 ≤ D i := by have := a0 i; unfold D; positivity
  have c0 (i) : 0 ≤ C i := by have := d0 i; unfold C; positivity
  refine ⟨(∑ i, C i)+1,add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => c0 i) zero_lt_one,fun B => ?_⟩
  have b : 1 ≤ (B:ℝ)+1 := by simp
  have q : 1 ≤ ((B:ℝ)+1)^2 := one_le_pow₀ b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one : (∑ i,C i) ≤ (∑ i,C i)+1) (by positivity))
  rw [sum_mul]
  apply union_bound
  intro i _
  let f := fun a => bad (px (P i) - px (comb P a))
  have uni : (((box r B).biUnion f).card : ℝ) ≤
      ((box r B).card:ℝ) * (D i * ((B:ℝ)+1)^2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply union_bound
    intro a ha
    have t := (bad_card (px (P i)-px (comb P a))).trans
      ((logHeight₁_sub_le _ _).trans (add_le_add le_rfl ((height_px _).trans (hk B a ha))))
    have e := le_mul_of_one_le_right (a0 i) q
    unfold D f
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    change _ ≤ A i + _ at t
    linarith
  have sz : ((box r B).card:ℝ) ≤ 2^r * ((B:ℝ)+1)^r := by
    rw [size,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hdi := d0 i
  have s := uni.trans (mul_le_mul_of_nonneg_right sz (by positivity))
  have hu := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (fixed (P i)) ((box r B).biUnion f))
  rw [Nat.cast_add] at hu
  refine hu.trans ((add_le_add
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n := r+2) b)) s).trans ?_)
  unfold C
  rw [pow_add]
  exact le_of_eq (by ring)

lemma count_box (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0)
    (X Z : ℝ) (hz : 0 < Z) (B : ℕ) (hb : 3*(X/Z) < ((B:ℝ)+1)^r) :
    count (exceptional P Z) X ≤ ((forbidden P B).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p h
  obtain ⟨hx,hp,_,Q,hq,he⟩ := mem_filter.mp h
  let : Fact p.Prime := ⟨hp⟩
  have hpx : (p:ℝ) ≤ X := by
    have e := (mem_Icc.mp (mem_filter.mp hx).1).2
    have u := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hx0 : 0 ≤ X := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at e
      omega
    exact (Nat.cast_le.mpr e).trans (Nat.floor_le hx0)
  by_contra hn
  have cap : (((comb Q).range.index:ℝ) * ((B:ℝ)+1)^r) ≤ 3*(p:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (comb Q).range.index (box_card P hq hn hind)).trans
      ((comb Q).range.index_mul_card.le.trans (points_card W p))
  rw [← mul_div_assoc,div_lt_iff₀ hz] at hb
  exact (not_lt_of_ge (cap.trans (by linarith : 3*(p:ℝ) ≤ 3*X)))
    (hb.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right he.le (by positivity)))
end Tail
end
end

section
-- Tail
open FiniteLevel SieveIndex SieveBalance Filter
open scoped Classical
noncomputable section
namespace Tail
variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

theorem tail [(Curve W).IsElliptic] (hr : 0 < r)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ X Z : ℝ, 0 < Z → Z ≤ 3*X →
      count (exceptional P Z) X ≤ H*(X/Z)^(1+2/(r:ℝ)) := by
  obtain ⟨C,hC,h⟩ := size_bound P
  refine ⟨C*2^(r+2)*3^(1+2/(r:ℝ)),by positivity,fun X Z hz hz' => ?_⟩
  have hx : 0 < X := by linarith
  let Y := 3*(X/Z)
  have hy : 1 ≤ Y := by unfold Y; rw [← mul_div_assoc,le_div_iff₀ hz]; linarith
  have hy' : 0 < Y := by linarith
  let R := Y^((r:ℝ)⁻¹)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hR : 1 ≤ R := Real.one_le_rpow hy (by positivity)
  have hR0 : 0 ≤ R := by linarith
  let B := ⌊R⌋₊
  have hB : Y < ((B:ℝ)+1)^r := by
    calc
      Y = R^r := (Real.rpow_inv_natCast_pow hy'.le hr.ne').symm
      _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one R) hR0 hr.ne'
  have hB' : (B:ℝ)+1 ≤ 2*R := by linarith [show (B:ℝ) ≤ R from Nat.floor_le hR0]
  refine ((count_box P hind X Z hz B hB).trans (h B)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB' (r+2)) hC.le).trans ?_
  have e : R^(r+2) = Y^(1+2/(r:ℝ)) := by
    unfold R
    rw [← Real.rpow_mul_natCast hy'.le]
    congr 1
    push_cast
    field_simp
  rw [mul_pow,e]
  unfold Y
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact le_of_eq (by ring)

theorem estimate [(Curve W).IsElliptic] (hr : 7 ≤ r)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) :
    TailEstimate r (finiteCount P) (count (gen P)) := by
  obtain ⟨H,hH,h⟩ := tail P (by omega) hind
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  intro Z hz hz'
  have hx0 : 0 < X := by linarith
  have h1 := (exponents (r := (r:ℝ)) (by exact_mod_cast hr)).2.1
  have h2 := Real.rpow_le_rpow_of_exponent_le hx h1
  rw [Real.rpow_one] at h2
  exact (bound P X Z).trans (h X Z ((Real.rpow_pos_of_pos hx0 _).trans_le hz) (by linarith))

end Tail
end
end
