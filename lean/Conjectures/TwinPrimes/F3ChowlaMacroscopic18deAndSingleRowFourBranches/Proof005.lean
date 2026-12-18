import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof004
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof001
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Elementary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof002

/- SingleZero -/
namespace Chowla05.Single
open Chowla02 Polynomial Finset
open scoped Classical

variable {n x N r m t u l : ℕ} {D a p : R3}

noncomputable def wr (N : ℕ) (p D a : R3) (v : V3 N) : R3 :=
  W (D*p) (D*(X^N+v.val)+a)

theorem zero_card [Fintype (V3 N)] (hD : D ≠ 0) (hp : p ≠ 0)
    (hl : p.natDegree + 3*l ≤ N) (a : R3) :
    (univ.filter (fun v : V3 N => wr N p D a v = 0)).card * 3^(2*l) ≤
      Fintype.card (V3 N) := by
  let _ := boxFintype l
  let J := V3 l × V3 l
  let E (z : J) : V3 N :=
    ⟨p*(X*z.1.val^3-X^2*z.2.val^3),mem_degreeLT.mpr (jet_mul_degree hl
      (jet_base_degree (mem_degreeLT.mp z.1.property) (mem_degreeLT.mp z.2.property)))⟩
  have hv (v : V3 N) (z : J) :
      wr N p D a (v+E z) = D^2*p^2*(z.1.val^3+X*z.2.val^3) + wr N p D a v := by
    change W (D*p) (D*(X^N+(v.val+p*(X*z.1.val^3-X^2*z.2.val^3)))+a) = _
    rw [← add_assoc,W_variation]
    have hh := W_jet p 1 z.1.val z.2.val
    simp only [one_pow,mul_one] at hh
    rw [hh,← mul_assoc]
    rfl
  have he : (univ : Finset J).card = 3^(2*l) := by
    unfold J
    rw [card_univ,Fintype.card_prod,degreeLT_card_three,← pow_add,two_mul]
  rw [← he, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun y : V3 N × J => y.1+E y.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨v,z⟩ h ⟨v',z'⟩ h' (hh : v+E z=v'+E z')
  have heq := congrArg (wr N p D a) hh
  have h₁ : wr N p D a v = 0 := (mem_filter.mp (mem_product.mp h).1).2
  have h₂ : wr N p D a v' = 0 := (mem_filter.mp (mem_product.mp h').1).2
  rw [hv,hv,h₁,h₂,add_zero,add_zero] at heq
  obtain ⟨hu,hw⟩ := jet_cubes_injective
    (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 2 hp)) heq)
  have hz : z=z' := Prod.ext (Subtype.ext hu) (Subtype.ext hw)
  rw [hz] at hh
  exact Prod.ext (add_right_cancel hh) hz

theorem Params.zero_loss (H : Params n x N r m t u) [Fintype (V3 N)]
    (hD : D ≠ 0) (hp : p ≠ 0) (hpr : p.natDegree = r) (a : R3) :
    (univ.filter (fun v : V3 N => wr N p D a v = 0)).card * 3^t * 3^(2*r) ≤
      Fintype.card (V3 N) := by
  have hr := H.hr
  have ht := H.short
  have hm := H.round
  have hs := H.shift
  have hl := H.length
  rw [mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3)
    (by omega : t+2*r ≤ 2*(m-1)))).trans (zero_card hD hp (by omega) a)

variable {I T S : Finset R3} {F G : R3}

structure Axes (n r : ℕ) (D a : R3) (I : Finset R3) : Prop where
  sub : I ⊆ primePool3 r
  good : ∀ p ∈ I, ¬p ∣ D*a
  upper : I.card ≤ 3^r
  lower : 3^r ≤ poolPrice n * I.card

theorem Axes.pos (A : Axes n r D a I) : 0 < I.card := by
  have h := A.lower
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
  exact (by positivity : 0 < 3^r).not_ge h

theorem axes_exists (H : Params n x N r m t u)
    (hD : D.Monic) (hd : D.natDegree = x) (ha : a ≠ 0) (had : a.natDegree ≤ n) :
    ∃ I, Axes n r D a I := by
  have hr := H.hr
  have hn := H.rn
  obtain ⟨hi,_,hcard⟩ := poolAxes_spec (r := r) (M := D) (L := 1) (h := a)
    (.inl ⟨hD,.inl monic_one⟩)
  have hde : (D*1*a).natDegree ≤ 10*n := by
    rw [mul_one]
    have := H.total
    have := natDegree_mul_le_of_le hd.le had
    omega
  have hh : 100*(n+1)*r ≤ 3^r :=
    (Nat.mul_le_mul_left _ hn).trans (H.supply.trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)))
  refine ⟨poolAxes r D 1 a,filter_subset _ _,fun p hp => ?_,hcard,?_⟩
  · simpa only [mul_one] using (hi p hp).2.2.2
  exact (poolAxes_count (by omega : 0 < r) (by simpa using mul_ne_zero hD.ne_zero ha)
    hde hh).trans (Nat.mul_le_mul_right _ (by unfold poolPrice; nlinarith))

noncomputable def coeff (I T : Finset R3) := ((I.card:ℂ)*T.card)⁻¹

noncomputable def raw (I T : Finset R3) (t : ℕ) (F : R3) : ℂ :=
  coeff I T * ((T.filter fun Z => Z ∣ F).card * (3:ℂ)^t)

noncomputable def cut (I T : Finset R3) (t : ℕ) (p F : R3) : ℂ :=
  if p ∈ I ∧ ¬p ∣ F then raw I T t F else 0

noncomputable def amp (n r : ℕ) : ℝ := (cost n r:ℝ) / 3^r

noncomputable def err (r : ℕ) : ℝ := ((3:ℝ)^(2*r))⁻¹

theorem coeff_norm (I T : Finset R3) : ‖coeff I T‖ = ((I.card:ℝ)*T.card)⁻¹ := by
  rw [coeff,norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast]

theorem raw_norm (I T : Finset R3) (t : ℕ) (F : R3) :
    ‖raw I T t F‖ = ((I.card:ℝ)*T.card)⁻¹ *
      (((T.filter fun Z => Z ∣ F).card:ℝ)*3^t) := by
  rw [raw,norm_mul,coeff_norm,norm_mul,Complex.norm_natCast,norm_pow]
  norm_num

theorem Band.raw_eq (B : Band n r t D T) (I : Finset R3) (p F G : R3) :
    pairMixture (poolPairs T {1}) (fun _ _ => coeff I T) p F G = raw I T t F := by
  let g (Z Y : R3) := coeff I T * witnessWeight Z Y p F G
  have he := poolPairs_sum (I := T) (J := {1}) (fun Z hz => (B.monic _ hz).1)
    (fun Y hy => (mem_singleton.mp hy).symm ▸ monic_one) g
  simp only [sum_singleton] at he
  refine he.trans ?_
  change (∑ Z ∈ T, coeff I T * witnessWeight Z 1 p F G) = _
  rw [← mul_sum,raw]
  congr 1
  calc
    _ = ∑ Z ∈ T, if Z ∣ F then (3:ℂ)^t else 0 := by
      refine sum_congr rfl fun Z hz => ?_
      simp [witnessWeight,(B.monic _ hz).2]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem Band.coeff_sum (B : Band n r t D T) (hi : 0 < I.card) :
    (∑ _p ∈ I, ∑ _z ∈ poolPairs T {1}, coeff I T) = 1 := by
  have ht := B.pos
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,B.pair_card,← mul_assoc,coeff]
  exact mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hi.ne') (Nat.cast_ne_zero.mpr ht.ne'))

theorem Band.raw_zero (B : Band n r t D T) (hi : 0 < I.card) :
    ‖raw I T t 0‖ = (I.card:ℝ)⁻¹ * 3^t := by
  have ht := B.pos
  rw [raw_norm,filter_true_of_mem (fun _ _ => dvd_zero _)]
  field_simp

theorem fee_cost (n r : ℕ) :
    2^(40*n/r) * fee n r * poolPrice n ≤ cost n r := by
  have h₁ : 2 ≤ poolPrice n := by unfold poolPrice; nlinarith
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left h₁ (40*n/r)))).trans ?_
  unfold fee cost
  rw [← pow_add,← pow_succ]
  refine Nat.pow_le_pow_right (poolPrice_pos n) ?_
  have h₂ : 40*n/r+10*n/r ≤ 100*n/r :=
    Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (by omega))
  omega

theorem Band.amp (B : Band n r t D T) (A : Axes n r D a I)
    (hr : 100 ≤ r) (hF : F ≠ 0) (hd : F.natDegree ≤ 3*n) :
    ‖raw I T t F‖ ≤ amp n r := by
  have hi := A.pos
  have ht := B.pos
  rw [raw_norm,Single.amp,le_div_iff₀ (by positivity),mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast calc
    _ ≤ 2^(40*n/r) * (fee n r * T.card) * (poolPrice n * I.card) :=
      Nat.mul_le_mul (Nat.mul_le_mul (B.dvd_card hr hF hd) B.supply) A.lower
    _ = I.card * T.card * (2^(40*n/r) * fee n r * poolPrice n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (fee_cost n r)

theorem Band.support (B : Band n r t D T) (A : Axes n r D a I)
    (hne : cut I T t p F ≠ 0) :
    ¬p ∣ D*a ∧ (¬p ∣ F) ∧ F ≠ 0 ∧ Witness r t D F := by
  by_cases hh : p ∈ I ∧ ¬p ∣ F
  · have h₀ : (T.filter (fun Z => Z ∣ F)).card ≠ 0 := by
      intro h
      simp [cut,hh,raw,h] at hne
    obtain ⟨Z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h₀)
    obtain ⟨hz',hd⟩ := mem_filter.mp hz
    exact ⟨A.good _ hh.1,hh.2,fun h => hh.2 (h ▸ dvd_zero _),B.witness hz' hd⟩
  exact (hne (ite_eq_right hh)).elim

theorem Params.deg (H : Params n x N r m t u)
    (hd : D.natDegree = x) (had : a.natDegree ≤ n)
    {V : R3} (hv : V.natDegree = N) :
    (D*V+a).natDegree ≤ n := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_mul_le_of_le hd.le hv.le).trans (by have := H.total; omega)) had

theorem Params.wdeg (H : Params n x N r m t u) (hd : D.natDegree = x)
    (had : a.natDegree ≤ n) {V : R3} (hv : V.natDegree = N)
    (hp : p.natDegree = r) : (W (D*p) (D*V+a)).natDegree ≤ 3*n := by
  have := natDegree_mul_le_of_le hd.le hp.le
  have := H.rn
  have := H.total
  have := H.deg hd had hv
  exact (W_natDegree_le _ _).trans (by omega)

end Chowla05.Single

namespace Chowla05.Single
open Chowla02 Polynomial Finset
open scoped Classical

variable {n x N r m t u : ℕ} {D a p F V : R3} {I T S : Finset R3}

theorem amp_nonneg (n r : ℕ) : 0 ≤ amp n r := by unfold amp; positivity

theorem Axes.mem (A : Axes n r D a I) (hp : p ∈ I) :
    p.Monic ∧ Irreducible p ∧ p.natDegree = r :=
  primePool3_spec r p (A.sub hp)

theorem sum_mean {α : Type} (s : Finset α) (hs : 0 < s.card) (f : α → ℝ)
    (b : ℝ) (h : ∀ x ∈ s, f x ≤ (s.card:ℝ)⁻¹*b) :
    ∑ x ∈ s, f x ≤ b := by
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity : (s.card:ℝ) ≠ 0),one_mul]

theorem Params.dual_error (H : Params n x N r m t u)
    (B : Band n r t D T) (A : Axes n r D a I)
    (χ : AddChar (V3 N) ℂ) {q : R3} (hq : q ≠ 0) (hqd : q.natDegree ≤ 6*(r/1000))
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < dualLength r m (r/1000) ∧ x.val = q*v) → χ x = 1) :
    ‖∑ p ∈ I, ∑ z ∈ poolPairs T {1}, coeff I T * dualRemainder p D 1 a 0 z χ‖ ≤ err r := by
  refine (norm_sum_le _ _).trans (sum_mean I A.pos _ _ ?_)
  intro p hp
  have ht := B.pos
  rw [← mul_sum,norm_mul,coeff_norm,mul_inv,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [inv_mul_le_iff₀ (by positivity),err,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact H.dual_bound B (A.mem hp).2.1 (A.mem hp).2.2 a χ hq hqd hχ

noncomputable def trim (I T : Finset R3) (t : ℕ) (F : R3) : ℂ :=
  if F = 0 then 0 else raw I T t F

theorem Params.trim_error (H : Params n x N r m t u) [Fintype (V3 N)]
    (B : Band n r t D T) (A : Axes n r D a I) (hD : D ≠ 0) :
    (Fintype.card (V3 N) : ℝ)⁻¹ *
      ∑ v : V3 N, ‖(∑ p ∈ I, boxWeight N D 1 a 0
        (pairMixture (poolPairs T {1}) (fun _ _ => coeff I T)) p v) -
        ∑ p ∈ I, trim I T t (wr N p D a v)‖ ≤ err r := by
  let G (p : R3) (v : V3 N) := if wr N p D a v = 0 then ‖raw I T t 0‖ else 0
  have hsum (v : V3 N) :
      ‖(∑ p ∈ I, boxWeight N D 1 a 0 (pairMixture (poolPairs T {1})
        (fun _ _ => coeff I T)) p v) - ∑ p ∈ I, trim I T t (wr N p D a v)‖ ≤
        ∑ p ∈ I, G p v := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    rw [boxWeight,weight,B.raw_eq]
    change ‖raw I T t (wr N p D a v) - trim I T t (wr N p D a v)‖ ≤ _
    by_cases hv : wr N p D a v = 0 <;> simp [hv,trim,G]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ => hsum v))
    (by positivity : (0:ℝ) ≤ (Fintype.card (V3 N) : ℝ)⁻¹)).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_mean I A.pos _ _ ?_
  intro p hp
  let U := univ.filter (fun v : V3 N => wr N p D a v = 0)
  have h₀ : (U.card:ℝ)*3^t*3^(2*r) ≤ Fintype.card (V3 N) := by
    exact_mod_cast H.zero_loss hD (A.mem hp).2.1.ne_zero (A.mem hp).2.2 a
  unfold G
  rw [← sum_filter,sum_const,nsmul_eq_mul,B.raw_zero A.pos]
  calc
    _ = (I.card:ℝ)⁻¹ * ((Fintype.card (V3 N):ℝ)⁻¹ * ((U.card:ℝ)*3^t)) := by
      unfold U
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_mul_le_iff₀ (by positivity),err,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact h₀

theorem Params.trim_amp (H : Params n x N r m t u)
    (B : Band n r t D T) (A : Axes n r D a I)
    (hd : D.natDegree = x) (had : a.natDegree ≤ n)
    (hv : V.natDegree = N) (hp : p.natDegree = r) :
    ‖trim I T t (W (D*p) (D*V+a))‖ ≤ amp n r := by
  unfold trim
  split
  · rw [norm_zero]
    exact amp_nonneg _ _
  · exact B.amp A ((by decide : 100 ≤ 10000).trans H.hr) (by assumption)
      (H.wdeg hd had hv hp)

theorem Params.cut_amp (H : Params n x N r m t u)
    (B : Band n r t D T) (A : Axes n r D a I)
    (hd : D.natDegree = x) (had : a.natDegree ≤ n)
    (hv : V.natDegree = N) (hp : p.natDegree = r) :
    ‖cut I T t p (W (D*p) (D*V+a))‖ ≤ amp n r := by
  unfold cut
  split
  · rename_i he
    refine B.amp A ((by decide : 100 ≤ 10000).trans H.hr) ?_ (H.wdeg hd had hv hp)
    exact fun hz => he.2 (hz ▸ dvd_zero _)
  · rw [norm_zero]
    exact amp_nonneg _ _

theorem Params.bad_error (H : Params n x N r m t u)
    (B : Band n r t D T) (A : Axes n r D a I)
    (hd : D.natDegree = x) (had : a.natDegree ≤ n)
    (hv : V.natDegree = N) :
    ‖(∑ p ∈ I, trim I T t (W (D*p) (D*V+a))) -
       ∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))‖ ≤ ((2*n/r:ℕ):ℝ)*amp n r := by
  have hn : 0 ≤ ((2*n/r:ℕ):ℝ)*amp n r := mul_nonneg (by positivity) (amp_nonneg _ _)
  by_cases hf : D*V+a = 0
  · simpa [hf,W,trim,cut] using hn
  let J := badAxes I D (D*V+a)
  have hj : J.card ≤ 2*n/r := by
    have hr := H.hr
    refine (badAxes_card (M := D) (I := I) (by omega : 0 < r) hf
      (fun _ hp => A.mem hp) ?_).trans (Nat.div_le_div_right
        ((H.deg hd had hv).trans (by omega)))
    intro p hp
    have hi := (A.mem hp).2.1
    exact (hi.coprime_iff_not_dvd.mpr (fun h => A.good p hp (h.mul_right a))).mul_right
      (PerfectField.separable_of_irreducible hi)
  have he : (∑ p ∈ I, trim I T t (W (D*p) (D*V+a))) -
       ∑ p ∈ I, cut I T t p (W (D*p) (D*V+a)) =
       ∑ p ∈ J, trim I T t (W (D*p) (D*V+a)) := by
    unfold J badAxes
    rw [← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun p hp => ?_
    by_cases h : p ∣ W (D*p) (D*V+a)
    · simp [h,cut]
    have hne : W (D*p) (D*V+a) ≠ 0 := fun hz => h (hz ▸ dvd_zero _)
    simp [h,cut,trim,hp,hne]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (amp n r)
    (fun p hp => H.trim_amp B A hd had hv (A.mem (mem_badAxes.mp hp).1).2.2)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (amp_nonneg _ _)

end Chowla05.Single

/- SingleCover -/
namespace Chowla05.Single
open Chowla02 Polynomial Finset
open scoped Classical

variable {n x N r m t u : ℕ} {D a p V : R3} {I T S : Finset R3}

theorem Params.low (H : Params n x N r m t u)
    [Fintype (V3 N)] (hS : Box S N) (B : Band n r t D T) (A : Axes n r D a I)
    (hD : D ≠ 0) (hd : D.natDegree = x) (had : a.natDegree ≤ n)
    (χ : AddChar (V3 N) ℂ) {q : R3} (hq : q ≠ 0) (hqd : q.natDegree ≤ 6*(r/1000))
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < dualLength r m (r/1000) ∧ x.val = q*v) → χ x = 1) :
    ‖coeffHat (fun v : V3 N => 1 - ∑ p ∈ I, cut I T t p (wr N p D a v)) χ‖ ≤
      err r + err r + ((2*n/r:ℕ):ℝ)*amp n r := by
  let f (v : V3 N) := ∑ p ∈ I, trim I T t (wr N p D a v)
  let g (v : V3 N) := ∑ p ∈ I, cut I T t p (wr N p D a v)
  have hf : ‖coeffHat (fun v => 1 - f v) χ‖ ≤ err r + err r :=
    mixture_truncate I (poolPairs T {1}) (fun _ _ => coeff I T)
      (B.coeff_sum A.pos) D 1 a 0 (fun _ F _ => trim I T t F) χ
      (H.dual_error B A χ hq hqd hχ) (H.trim_error B A hD)
  have hfg : ‖coeffHat (fun v => f v - g v) χ‖ ≤ ((2*n/r:ℕ):ℝ)*amp n r := by
    let loss (V : R3) := ‖(∑ p ∈ I, trim I T t (W (D*p) (D*V+a))) -
      ∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))‖
    refine (coeffHat_l1_bound _ _).trans ((energy_monic S hS loss).ge.trans ?_)
    have hpos : (0:ℝ) < S.card := by rw [monicBoxCard hS]; positivity
    rw [inv_mul_le_iff₀ hpos,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun V hv => H.bad_error B A hd had ((hS V).mp hv).2)
  change ‖coeffHat (fun v => 1-g v) χ‖ ≤ _
  rw [coeffHat_sub] at hf hfg ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coeffHat f χ) _).trans (add_le_add hf hfg)

theorem Params.energy (H : Params n x N r m t u)
    (hS : Box S N) (B : Band n r t D T) (A : Axes n r D a I)
    (hd : D.natDegree = x) (had : a.natDegree ≤ n) :
    ∑ p ∈ I, (S.card:ℝ)⁻¹ *
        ∑ V ∈ S, ‖cut I T t p (W (D*p) (D*V+a))‖^2 ≤ (I.card:ℝ)*(amp n r)^2 := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  have hs : (0:ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  rw [inv_mul_le_iff₀ hs,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun V hv => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (H.cut_amp B A hd had
    ((hS V).mp hv).2 (A.mem hp).2.2) 2

theorem Params.saving (H : Params n x N r m t u) (A : Axes n r D a I) :
    (3:ℝ)^(12*(r/1000)+4) * (err r + err r + ((2*n/r:ℕ):ℝ)*amp n r)^2 +
      (3:ℝ)^(r-r/1000) * ((I.card:ℝ)*(amp n r)^2) ≤ (((3:ℝ)^u)⁻¹)^2 := by
  have hr := H.hr
  have hu := H.small
  have hp := H.pos
  have hn : 2*n/r ≤ 3^u := by
    refine (Nat.div_le_self _ _).trans ((show 2*n ≤ poolPrice n by
      unfold poolPrice; nlinarith).trans (le_trans ?_ H.price))
    exact Nat.le_self_pow (by simp : 100*n/r+20 ≠ 0) _
  refine axisEnergy (by omega : 0 < r) (by omega) (by omega)
    A.upper hn (amp_nonneg _ _) (by unfold err; positivity) ?_ ?_
  · rw [amp,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.price
  · rw [err,← two_mul,two_mul r,pow_add,mul_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ (by positivity : (3:ℝ)^r ≠ 0),mul_one]
    have hl : ((3:ℝ)^r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have ht : (3:ℝ)^1 ≤ 3^u := pow_le_pow_right₀ (by norm_num) hp
    linarith

theorem Params.shift_degree (H : Params n x N r m t u) (hpr : p.natDegree = r)
    (z : R3) (hz : z.degree < m) : (p*z^3).degree < N := by
  by_cases h : z = 0
  · simp [h]
  have hd := (natDegree_lt_iff_degree_lt h).mpr hz
  have hr := H.round
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (p*z^3).natDegree < N
  refine natDegree_mul_le.trans_lt ?_
  rw [natDegree_pow]
  omega

theorem Params.control (H : Params n x N r m t u)
    (hS : Box S N) (B : Band n r t D T) (A : Axes n r D a I)
    (hD : D ≠ 0) (hd : D.natDegree = x) (had : a.natDegree ≤ n) :
    Control n r t u D a S (cut I T t) := by
  let _ := boxFintype N
  have hr := H.hr
  have hs := H.shift
  have hl := H.length
  refine ⟨?_,fun _ _ _ _ h => B.support A h,?_⟩
  · intro V hv p hp
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 3^r)).mp (H.cut_amp B A hd had
      ((hS V).mp hv).2 (primePool3_spec r p hp).2.2)
  have he (V : R3) :
      (∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))) =
      ∑ p ∈ primePool3 r, cut I T t p (W (D*p) (D*V+a)) := by
    exact sum_subset A.sub fun p _ hp => by simp [cut,hp]
  simp_rw [← he]
  refine cover_from_local_frequency_bounds (k := r/1000) (by omega) (by omega)
    H.shift H.round hS I (fun p hp => ⟨(A.mem hp).1,(A.mem hp).2.2⟩)
    (fun p hp => H.shift_degree (A.mem hp).2.2)
    D 1 a 0 (fun p F _ => cut I T t p F) ?_ (H.energy hS B A hd had) (H.saving A)
  rintro χ ⟨q,hq,hqd,hχ⟩
  exact H.low hS B A hD hd had χ hq hqd hχ

theorem cover : ShortCover := by
  intro n x N r m t u H D a S hD hd ha had hS
  obtain ⟨T,B⟩ := band_exists H hD.ne_zero hd
  obtain ⟨I,A⟩ := axes_exists H hD hd ha had
  exact ⟨_,H.control hS B A hD.ne_zero hd had⟩


theorem average (H : Params n x N r m t u) (hS : Box S N) {J : Finset R3}
    (hJ : ∀ D ∈ J, D.Monic ∧ D.natDegree = x)
    (ha : a ≠ 0) (had : a.natDegree ≤ n) :
    ∃ ρ : R3 → R3 → R3 → ℂ,
      (∀ D ∈ J, Control n r t u D a S (ρ D)) ∧
      (∑ D ∈ J, ∑ V ∈ S, ‖1 - ∑ p ∈ primePool3 r,
        ρ D p (W (D*p) (D*V+a))‖^2) ≤ (J.card:ℝ)*((S.card:ℝ)*(((3:ℝ)^u)⁻¹)^2) := by
  have hh (D : R3) (h : D ∈ J) := cover H (hJ D h).1 (hJ D h).2 ha had hS
  choose! ρ hρ using hh
  refine ⟨ρ,hρ,?_⟩
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun D h => (hρ D h).error

theorem sign (lam : ZMod 3) (hlam : lam = 1 ∨ lam = -1) (D p V h : R3) :
    W (C lam*D*p) (C lam*D*V+h) = W (D*p) (D*V+C lam*h) := by
  have hsq : (C lam:R3)^2 = 1 := by rcases hlam with h|h <;> simp [h]
  rw [show C lam*D*p = C lam*(D*p) by ring,
    show C lam*D*V+h = C lam*(D*V+C lam*h) by rw [mul_add,← mul_assoc,← mul_assoc,← sq,hsq,one_mul],
    W_mul_both,hsq,one_mul]

end Chowla05.Single

/- PairAverage05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {N n x y z r t m k l K : ℕ} {U H I A B F G M L a b p : R3}
  {mu : R3 → ℤ} {c d ψ : R3 → ℂ} {C Q : ℝ} {S T V : Finset R3}

theorem cube_degree (hdeg : p.natDegree+3*(U.natDegree+m) ≤ N)
    (w : V3 m) : (p*(U*w.val)^3).degree < ↑N := by

  have hw : (U*w.val).degree < ↑(U.natDegree+m) :=
    jet_mul_degree (le_refl _) (mem_degreeLT.mp w.property)
  have hcube : ((U*w.val)^3).degree < ↑(3*(U.natDegree+m)) := by
    by_cases hz : U*w.val = 0
    · rw [hz,zero_pow (by decide : (3:ℕ) ≠ 0),degree_zero]; exact WithBot.bot_lt_coe _
    have h := (natDegree_lt_iff_degree_lt hz).mpr hw
    rw [← natDegree_lt_iff_degree_lt (pow_ne_zero 3 hz),natDegree_pow]
    omega
  exact jet_mul_degree hdeg hcube

theorem cube_shift (hV : Box V N) (hx : F ∈ V) (hdeg : p.natDegree+3*(U.natDegree+m) ≤ N)
    (w : V3 m) : F+p*(U*w.val)^3 ∈ V := by
  obtain ⟨hf,hN⟩ := (hV _).mp hx
  have hlt : (p*(U*w.val)^3).degree < F.degree := by
    rw [degree_eq_natDegree hf.ne_zero,hN]
    exact cube_degree hdeg w
  exact (hV _).mpr ⟨hf.add_of_left hlt,(natDegree_add_eq_left_of_degree_lt hlt).trans hN⟩

theorem average_cubes (hV : Box V N) [Fintype (V3 m)]
    (hdeg : p.natDegree+3*(U.natDegree+m) ≤ N) (f : R3 → ℂ) (B R : ℝ) (hr : 0 ≤ R)
    (hf : ∀ v ∈ V, ‖∑ w : V3 m, f (v+p*(U*w.val)^3)‖ * R ≤ B*3^m) :
    ‖∑ v ∈ V, f v‖ * R ≤ V.card * B := by
    have he (w : V3 m) :
        ∑ v ∈ V, f (v+p*(U*w.val)^3) = ∑ v ∈ V, f v :=
      monic_translate hV _ (cube_degree hdeg w) f
    have h : (∑ v ∈ V, ∑ w : V3 m, f (v+p*(U*w.val)^3)) =
        ((3:ℂ)^m)*(∑ v ∈ V, f v) := by
      rw [sum_comm]
      simp_rw [he]
      rw [sum_const,card_univ,degreeLT_card_three,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    have h' := mul_le_mul_of_nonneg_right
      (norm_sum_le V (fun v => ∑ w : V3 m, f (v+p*(U*w.val)^3))) hr
    rw [h,norm_mul,norm_pow,Complex.norm_ofNat,sum_mul,mul_assoc] at h'
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^m)
    refine h'.trans ((sum_le_sum hf).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
    ring


structure Ready (r t : ℕ) (A F B G : R3) : Prop where
  left : ∃ S : Finset R3, (∑ P ∈ S,P.natDegree) = t ∧ ActiveSet (r/10) (r/2) A F S
  right : ∃ T : Finset R3, (∑ P ∈ T,P.natDegree) = t ∧ ActiveSet (r/10) (r/2) B G T
  sep : Separate (r/10) A F B G
  hc : IsCoprime F A
  hc' : IsCoprime G B

def onAxis (M L a b p : R3) (ρ : R3 → R3 → ℂ) (v : R3) :=
  ρ (W (M*p) (M*v+a)) (W (L*p) (L*v+b))

def sample (M L a b p : R3) (ρ : R3 → R3 → ℂ) (ψ : R3 → ℂ) (f g : R3 → ℂ)
    (v : R3) := onAxis M L a b p ρ v * ψ v * (f (M*v+a) * g (L*v+b))



variable {ρ : R3 → R3 → ℂ}

structure LocalPair (V : Finset R3) (M L a b p : R3) (ρ : R3 → R3 → ℂ)
    (n x r t : ℕ) (Q : ℝ) : Prop where
  hp : p.natDegree = r
  hM : M.natDegree = x
  hL : L.natDegree = x
  amp : ∀ v ∈ V, ‖onAxis M L a b p ρ v‖ ≤ Q
  row : ∀ v ∈ V, (M*v+a).Monic ∧ (M*v+a).natDegree = n ∧
      (L*v+b).Monic ∧ (L*v+b).natDegree = n
  ready : ∀ v ∈ V, onAxis M L a b p ρ v ≠ 0 →
      Ready r t (M*p) (M*v+a) (L*p) (L*v+b)

theorem sample_shift (M L a b p U : R3) (ρ : R3 → R3 → ℂ)
    (hψ : Character ψ) (f g : R3 → ℂ) (v : R3) :
    ∃ χ : AddChar (V3 m) ℂ, ∀ w : V3 m,
      sample M L a b p ρ ψ f g (v+p*(U*w.val)^3) =
      (onAxis M L a b p ρ v * ψ v) *
        (χ w * (f (M*v+a+M*p*(U*w.val)^3) * g (L*v+b+L*p*(U*w.val)^3))) := by
  obtain ⟨χ,hχ⟩ := pairFiber_char m (p*U^3) ψ hψ.1 hψ.2.1
  refine ⟨χ,fun w => ?_⟩
  obtain ⟨h₁,h₂⟩ := W_pair_shift M L v a b p (U*w.val)
  rw [sample,onAxis,h₁,h₂,onAxis,hψ.2.1,hχ,
    show M*(v+p*(U*w.val)^3)+a = M*v+a+M*p*(U*w.val)^3 by ring,
    show L*(v+p*(U*w.val)^3)+b = L*v+b+L*p*(U*w.val)^3 by ring,
    mul_pow,← mul_assoc p]
  simp only [mul_assoc]

theorem sample_portion (R : PairBudget n x y z r t m k l)
    (D : LocalPair V M L a b p ρ n x r t Q) (hV : Box V N)
    (hmu : IsMobius3 mu) (hK : Sparse.DivCap (12*n) K) (hC : 0 < C) (hQ : 0 ≤ Q)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ C)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ C)
    (hu : U.Monic) (hU : U.natDegree < r/10) (hdeg : p.natDegree+3*(U.natDegree+m) ≤ N)
    (hm : H.Monic) (hi : I.Monic) (hh : H ∣ U) (hh' : I ∣ U) (hψ : Character ψ) :
    ‖∑ v ∈ V, sample M L a b p ρ ψ (portion mu y c U H) (portion mu z d U I) v‖ *
      3^(m/Sparse.fixedDen l (k+1)) ≤ V.card * (Q * pairCost y z k l K C) := by
  let _ := boxFintype m
  refine average_cubes hV hdeg _ _ _ (by positivity) ?_
  intro v hv
  obtain ⟨χ,hχ⟩ := sample_shift (m := m) M L a b p U ρ hψ
    (portion mu y c U H) (portion mu z d U I) v
  simp_rw [hχ]
  rw [← mul_sum,norm_mul,norm_mul,hψ.2.2,mul_one,mul_assoc,mul_assoc Q]
  by_cases hz : onAxis M L a b p ρ v = 0
  · rw [hz,norm_zero,zero_mul]
    exact mul_nonneg hQ (mul_nonneg (pairCost_nonneg _ _ _ _ _ _) (by positivity))
  obtain ⟨⟨S,hs,h₁⟩,⟨T,ht,h₂⟩,hsep,hA,hB⟩ := D.ready v hv hz
  obtain ⟨_,hf,_,hg⟩ := D.row v hv
  refine mul_le_mul (D.amp v hv) (shifted_pair R hmu hK hC hc hd hu hU hm hi hh hh'
    (natDegree_mul_le_of_le D.hM.le D.hp.le) (natDegree_mul_le_of_le D.hL.le D.hp.le)
    hf hg h₁ h₂ hs ht hsep hA hB ?_ ?_ χ) (by positivity) hQ
  · intro w
    obtain ⟨h₃,h₄,_⟩ := D.row _ (cube_shift hV hv hdeg w)
    rw [show M*v+a+M*p*(U*w.val)^3 = M*(v+p*(U*w.val)^3)+a by ring]
    exact ⟨h₃,h₄.trans hf.symm⟩
  · intro w
    obtain ⟨_,_,h₃,h₄⟩ := D.row _ (cube_shift hV hv hdeg w)
    rw [show L*v+b+L*p*(U*w.val)^3 = L*(v+p*(U*w.val)^3)+b by ring]
    exact ⟨h₃,h₄.trans hg.symm⟩

end
end Chowla05




namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {N n x y z r t m k l K j : ℕ} {M L a b p : R3}
  {mu : R3 → ℤ} {c d ψ : R3 → ℂ} {C Q : ℝ} {V : Finset R3}
  {ρ : R3 → R3 → ℂ}

def cutGamma (mu : R3 → ℤ) (y j : ℕ) (c : R3 → ℂ) (f : R3) :=
  if tailLarge j f then (0:ℂ) else gamma mu y c f

theorem sum_bound_pow {α : Type*} {s : Finset α} {f : α → ℂ} {R B : ℝ} {e : ℕ}
    (hs : s.card ≤ 3^e) (hr : 0 ≤ R) (hb : 0 ≤ B)
    (hf : ∀ x ∈ s, ‖f x‖ * R ≤ B) : ‖∑ x ∈ s, f x‖ * R ≤ 3^e * B := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb

theorem tailBox_count (j : ℕ) : (tailBox j).card ≤ 3^(3*j) :=
  (card_filter_le _ _).trans_eq (basisBox_card _)

theorem extra_count (a : R3) (hb : b ∈ tailBox j) :
    (extras a b).card ≤ 3^(3*j) := by
  have ht : extras a b ⊆ basisBox (3*j) := by
    intro i hi
    obtain ⟨hm,_,hd⟩ := mem_tailBox.mp hb
    obtain ⟨him,hdiv,_⟩ := (mem_extras hm).mp hi
    exact (basisBox_mem _ _).mpr ((natDegree_lt_iff_degree_lt him.ne_zero).mp
      ((natDegree_le_of_dvd hdiv hm.ne_zero).trans_lt hd))
  exact (card_le_card ht).trans_eq (basisBox_card _)

theorem sample_split (D : LocalPair V M L a b p ρ n x r t Q)
    (mu : R3 → ℤ) (ψ c d : R3 → ℂ) (y z j : ℕ) :
    (∑ v ∈ V, sample M L a b p ρ ψ (cutGamma mu y j c) (cutGamma mu z j d) v) =
    ∑ f ∈ tailBox j, ∑ g ∈ tailBox j, ∑ i ∈ extras f g, ∑ u ∈ extras g f, ∑ v ∈ V,
      sample M L a b p ρ ψ (portion mu y c (f*g) (f*i)) (portion mu z d (f*g) (g*u)) v := by
  have h (v : R3) (hv : v ∈ V) :
      sample M L a b p ρ ψ (cutGamma mu y j c) (cutGamma mu z j d) v =
      ∑ f ∈ tailBox j, ∑ g ∈ tailBox j, ∑ i ∈ extras f g, ∑ u ∈ extras g f,
        sample M L a b p ρ ψ (portion mu y c (f*g) (f*i)) (portion mu z d (f*g) (g*u)) v := by
    unfold sample cutGamma
    rw [← pair_split mu y z j c d (D.row v hv).1 (D.row v hv).2.2.1]
    simp only [mul_sum]
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm


theorem sum_tail_bound {R B : ℝ} {f : R3 → R3 → R3 → R3 → ℂ}
    (hr : 0 ≤ R) (hb : 0 ≤ B)
    (hf : ∀ a ∈ tailBox j, ∀ b ∈ tailBox j, ∀ i ∈ extras a b, ∀ u ∈ extras b a,
      ‖f a b i u‖ * R ≤ B) :
    ‖∑ a ∈ tailBox j, ∑ b ∈ tailBox j, ∑ i ∈ extras a b, ∑ u ∈ extras b a,
      f a b i u‖ * R ≤ 3^(12*j) * B := by
  have hn : 0 ≤ (3:ℝ)^(3*j) := by positivity
  have he : (3:ℝ)^(12*j) * B = 3^(3*j) * (3^(3*j) * (3^(3*j) * (3^(3*j) * B))) := by
    rw [show 12*j = 3*j+(3*j+(3*j+3*j)) by omega]
    simp only [pow_add,mul_assoc]
  rw [he]
  exact sum_bound_pow (tailBox_count j) hr (mul_nonneg hn (mul_nonneg hn (mul_nonneg hn hb)))
    fun a ha => sum_bound_pow (tailBox_count j) hr (mul_nonneg hn (mul_nonneg hn hb))
      fun b hb' => sum_bound_pow (extra_count a hb') hr (mul_nonneg hn hb)
        fun i hi => sum_bound_pow (extra_count b ha) hr hb (hf a ha b hb' i hi)

theorem sample_estimate (R : PairBudget n x y z r t m k l)
    (D : LocalPair V M L a b p ρ n x r t Q) (hV : Box V N)
    (hmu : IsMobius3 mu) (hK : Sparse.DivCap (12*n) K) (hC : 0 < C) (hQ : 0 ≤ Q)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ C)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ C)
    (hj : 6*j ≤ r/10) (hdeg : r+3*(6*j+m) ≤ N) (hψ : Character ψ) :
    ‖∑ v ∈ V, sample M L a b p ρ ψ (cutGamma mu y j c) (cutGamma mu z j d) v‖ *
      3^(m/Sparse.fixedDen l (k+1)) ≤
        3^(12*j) * (V.card * (Q * pairCost y z k l K C)) := by
  rw [sample_split D]
  refine sum_tail_bound (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hQ (pairCost_nonneg _ _ _ _ _ _))) ?_
  intro f hf g hg i hi u hu
  obtain ⟨hm,_,hd₁⟩ := mem_tailBox.mp hf
  obtain ⟨hn,_,hd₂⟩ := mem_tailBox.mp hg
  obtain ⟨h₁,h₂⟩ := extra_product hm hn hi
  obtain ⟨h₃,h₄⟩ := extra_product hn hm hu
  rw [mul_comm g f] at h₄
  have hfg : (f*g).natDegree < 6*j := by rw [hm.natDegree_mul hn]; omega
  have hps : p.natDegree+3*((f*g).natDegree+m) ≤ N := by rw [D.hp]; omega
  exact sample_portion R D hV hmu hK hC hQ hc hd (hm.mul hn) (hfg.trans_le hj)
    hps h₁ h₃ h₂ h₄ hψ

end
end Chowla05




namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {n x N r t u : ℕ} {p D M L a b : R3} {V : Finset R3}
  {ρ τ : R3 → ℂ} {Q : ℝ}

structure AxisRow (V : Finset R3) (M a p : R3) (ρ : R3 → ℂ)
    (n x r t : ℕ) (Q : ℝ) : Prop where
  deg : M.natDegree = x
  shape : ∀ v ∈ V, (M*v+a).Monic ∧ (M*v+a).natDegree = n
  amp : ∀ v ∈ V, ‖ρ (W (M*p) (M*v+a))‖ ≤ Q
  cop : IsCoprime M a
  support : ∀ v ∈ V, ρ (W (M*p) (M*v+a)) ≠ 0 →
    ¬p ∣ M*a ∧ ¬p ∣ W (M*p) (M*v+a) ∧
    W (M*p) (M*v+a) ≠ 0 ∧ Single.Witness r t M (W (M*p) (M*v+a))

theorem axis_of_control {lam : ZMod 3} (hl : lam = 1 ∨ lam = -1)
    {w : R3 → R3 → ℂ} (h : Single.Control n r t u D (C lam*a) V w)
    (hp : p ∈ primePool3 r) (hd : D.natDegree = x) (hc : IsCoprime D a)
    (hs : ∀ v ∈ V, (C lam*D*v+a).Monic ∧ (C lam*D*v+a).natDegree = n) :
    AxisRow V (C lam*D) a p (w p) n x r t ((Single.cost n r:ℝ)/3^r) := by
  have hz : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide
  have hu : IsUnit (C lam : R3) := (isUnit_iff_ne_zero.mpr hz).map C
  refine ⟨by rw [natDegree_C_mul hz,hd],hs,?_,
    (isCoprime_mul_unit_left_left hu D a).mpr hc,?_⟩
  · intro v hv
    rw [Single.sign lam hl,le_div_iff₀ (by positivity : (0:ℝ) < 3^r)]
    exact h.amp v hv p hp
  intro v hv
  rw [Single.sign lam hl]
  intro hne
  obtain ⟨h₁,h₂,h₃,S,hS,h₄⟩ := h.support v hv p hp hne
  refine ⟨by rwa [mul_assoc,mul_left_comm],h₂,h₃,S,hS,?_⟩
  intro P hP
  obtain ⟨hm,hi,hlo,hhi,hn,hdiv⟩ := h₄ P hP
  exact ⟨hm,hi,hlo,hhi,fun hpd => hn
    ((hi.prime.dvd_or_dvd hpd).resolve_left (fun hpc => hi.not_isUnit (isUnit_of_dvd_unit hpc hu))),
    hdiv⟩

def CleanPair (M L p : R3) (r : ℕ) (X Y : R3) : Prop :=
  (∀ P ∈ FqtPellet.avoid X (M*p), r/10 ≤ P.natDegree → P.natDegree ≤ r/2 → ¬ P^2 ∣ X) ∧
  (∀ P ∈ FqtPellet.avoid Y (L*p), r/10 ≤ P.natDegree → P.natDegree ≤ r/2 → ¬ P^2 ∣ Y) ∧
  ∀ P ∈ FqtPellet.avoid X (M*p), P ∈ FqtPellet.avoid Y (L*p) → P.natDegree < r/10

def guarded (M L p : R3) (r : ℕ) (ρ τ : R3 → ℂ) (X Y : R3) : ℂ :=
  if CleanPair M L p r X Y then ρ X * conj (τ Y) else 0


theorem AxisRow.primitive (H : AxisRow V M a p ρ n x r t Q) (hp : Irreducible p)
    (v : R3) (hn : ¬ p ∣ W (M*p) (M*v+a)) : IsCoprime (M*v+a) (M*p) := by
  have h₁ : IsCoprime M (M*v+a) := H.cop.mul_add_left_right v
  have h₂ : IsCoprime p (M*v+a) :=
    hp.coprime_iff_not_dvd.mpr (fun h => hn ((axis_dvd_W_iff_mul hp).mpr (h.mul_left _)))
  exact (h₁.mul_left h₂).symm

theorem AxisRow.pair (H : AxisRow V M a p ρ n x r t Q) (J : AxisRow V L b p τ n x r t Q)
    (hi : Irreducible p) (hp : p.natDegree = r) (hr : 0 < r) :
    LocalPair V M L a b p (guarded M L p r ρ τ) n x r t (Q^2) := by
  refine ⟨hp,H.deg,J.deg,?_,fun v hv => ⟨(H.shape v hv).1,(H.shape v hv).2,J.shape v hv⟩,?_⟩
  · intro v hv
    unfold onAxis guarded
    split
    · rw [norm_mul,RCLike.norm_conj,sq]
      exact mul_le_mul (H.amp v hv) (J.amp v hv) (norm_nonneg _)
        ((norm_nonneg _).trans (H.amp v hv))
    · rw [norm_zero]
      exact sq_nonneg _
  intro v hv hw
  unfold onAxis guarded at hw
  split at hw
  · rename_i hh
    have hρ := left_ne_zero_of_mul hw
    have hτ : τ (W (L*p) (L*v+b)) ≠ 0 := by
      intro h
      exact hw (by rw [h,map_zero,mul_zero])
    obtain ⟨_,h₁,hz,hu⟩ := H.support v hv hρ
    obtain ⟨_,h₂,hy,ht⟩ := J.support v hv hτ
    exact ⟨single_active hi hp hr hu hz hh.1,single_active hi hp hr ht hy hh.2.1,hh.2.2,
      H.primitive hi v h₁,J.primitive hi v h₂⟩
  · exact (hw rfl).elim

def pairBad (V : Finset R3) (M L a b p : R3) (r : ℕ) :=
  V.filter fun v => W (M*p) (M*v+a) ≠ 0 ∧ W (L*p) (L*v+b) ≠ 0 ∧
    ¬ CleanPair M L p r (W (M*p) (M*v+a)) (W (L*p) (L*v+b))

theorem pairBad_card (hV : Box V N) (hp : p.natDegree = r) (hr : 100 ≤ r)
    (hlen : 4*r ≤ N)
    (hdet : W (p*(M*L)) (M*b-L*a) ≠ 0)
    (hn : (W (p*(M*L)) (M*b-L*a)).natDegree ≤ 4*n) :
    (pairBad V M L a b p r).card * 3^(r/10-1) ≤ (2*(r/2+1)+4*n)*V.card := by
  let B := V.filter fun v => W (M*p) (M*v+a) ≠ 0 ∧ W (L*p) (L*v+b) ≠ 0 ∧
      ¬ NoLargeOverlap M L a b p v (r/10-1)
  let S := bandExceptions V (r/10) (r/2) M a p
  let T := bandExceptions V (r/10) (r/2) L b p
  have hs : pairBad V M L a b p r ⊆ S ∪ T ∪ B := by
    intro v hv
    obtain ⟨hx,h₁,h₂,hc⟩ := mem_filter.mp hv
    by_contra hf
    apply hc
    refine ⟨?_,?_,?_⟩
    · by_contra h
      exact hf (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h₁,h⟩)))
    · by_contra h
      exact hf (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h₂,h⟩)))
    · have ho : NoLargeOverlap M L a b p v (r/10-1) := by
        by_contra h
        exact hf (mem_union_right _ (mem_filter.mpr ⟨hx,h₁,h₂,h⟩))
      intro P hg hh
      have := ho P hg hh
      omega
  have hb : B.card * 3^(r/10-1) ≤ 4*n*V.card :=
    (sharedUnion V hV (M := M) (L := L) (a := a) (b := b) rfl
      (by omega : p.natDegree + 3*(r/10-1) ≤ N) hdet).trans
      (Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans hn))
  have hst : (S ∪ T).card*3^(r/10-1) ≤ 2*(r/2+1)*V.card := by
    have h₁ := bandExceptions_card hV M a (r/10) (by omega : p.natDegree+3*(r/2) ≤ N)
    have h₂ := bandExceptions_card hV L b (r/10) (by omega : p.natDegree+3*(r/2) ≤ N)
    refine (Nat.mul_le_mul (card_union_le S T)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le (r/10) 1))).trans ?_
    rw [add_mul,two_mul,add_mul]
    exact add_le_add h₁ h₂
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add hst hb

end
end Chowla05

/- DivMoment05 -/
/- Counting moments by splitting one divisor at a time.
No bound depending exponentially on the degree is used for the diagonal. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def tau (f : R3) : ℝ := (monicDivisors05 f).card

variable {f g a b : R3} {n d e k : ℕ}

theorem tau_nonneg (f : R3) : 0 ≤ tau f := Nat.cast_nonneg _

theorem one_le_tau (hf : f.Monic) : 1 ≤ tau f := by
  have h : 1 ∈ monicDivisors05 f := (mem_monicDivisors05 hf.ne_zero).mpr ⟨monic_one,one_dvd _⟩
  unfold tau
  exact_mod_cast (card_pos.mpr ⟨_,h⟩ : 0 < (monicDivisors05 f).card)

theorem tau_mul (hf : f.Monic) (hg : g.Monic) : tau (f*g) ≤ tau f * tau g := by
  have ht : monicDivisors05 (f*g) ⊆
      (monicDivisors05 f ×ˢ monicDivisors05 g).image (fun z => z.1*z.2) := by
    intro D hD
    obtain ⟨hm,hd⟩ := (mem_monicDivisors05 (hf.mul hg).ne_zero).mp hD
    obtain ⟨u,v,hu,hu',hv,hv',he⟩ := monic_split_exists hf hg hm hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨(mem_monicDivisors05 hf.ne_zero).mpr ⟨hu,hu'⟩,
       (mem_monicDivisors05 hg.ne_zero).mpr ⟨hv,hv'⟩⟩,he.symm⟩
  have h := (card_le_card ht).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

theorem tau_dvd (hf : f.Monic) (hg : g.Monic) (hd : f ∣ g) : tau f ≤ tau g := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro D hD
  obtain ⟨hm,h⟩ := (mem_monicDivisors05 hf.ne_zero).mp hD
  exact (mem_monicDivisors05 hg.ne_zero).mpr ⟨hm,h.trans hd⟩

theorem split_sum {A : Type} [AddCommMonoid A] (n d : ℕ) (hd : d ≤ n)
    (F : R3 → R3 → A) :
    (∑ f ∈ countMonicBox n, ∑ a ∈ (monicDivisors05 f).filter (fun a => a.natDegree = d),
       F a (f /ₘ a)) =
    ∑ a ∈ countMonicBox d, ∑ b ∈ countMonicBox (n-d), F a b := by
  rw [sum_sigma' (σ := fun _ : R3 => R3), ← sum_product']
  symm
  refine sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hma,hda⟩ := (countMonicBox_mem _ _).mp ha
    obtain ⟨hmb,hdb⟩ := (countMonicBox_mem _ _).mp hb
    refine mem_sigma.mpr ⟨(countMonicBox_mem _ _).mpr ⟨hma.mul hmb,?_⟩,
      mem_filter.mpr ⟨(mem_monicDivisors05 (hma.mul hmb).ne_zero).mpr
        ⟨hma,dvd_mul_right a b⟩,hda⟩⟩
    change (a*b).natDegree = n
    rw [natDegree_mul hma.ne_zero hmb.ne_zero,hda,hdb,Nat.add_sub_of_le hd]
  · rintro ⟨a,b⟩ h ⟨c,d'⟩ _ he
    have ha := ((countMonicBox_mem _ _).mp (mem_product.mp h).1).1
    have he₁ : a*b = c*d' := congrArg Sigma.fst he
    have he₂ : a = c := congrArg (fun z : Σ _ : R3, R3 => z.2) he
    subst c
    exact Prod.ext rfl (mul_left_cancel₀ ha.ne_zero he₁)
  · rintro ⟨f,a⟩ h
    obtain ⟨hf,ha⟩ := mem_sigma.mp h
    obtain ⟨hm,hn⟩ := (countMonicBox_mem _ _).mp hf
    obtain ⟨ha,hda⟩ := mem_filter.mp ha
    dsimp only at hm hn ha hda
    obtain ⟨hma,b,rfl⟩ := (mem_monicDivisors05 hm.ne_zero).mp ha
    have hmb := hma.of_mul_monic_left hm
    refine ⟨(a,b),mem_product.mpr ⟨(countMonicBox_mem _ _).mpr ⟨hma,hda⟩,
        (countMonicBox_mem _ _).mpr ⟨hmb,?_⟩⟩,rfl⟩
    rw [natDegree_mul hma.ne_zero hmb.ne_zero] at hn
    change b.natDegree = n-d
    omega
  · rintro ⟨a,b⟩ h
    have ha := ((countMonicBox_mem _ _).mp (mem_product.mp h).1).1
    change F a b = F a ((a*b) /ₘ a)
    rw [mul_divByMonic_cancel_left _ ha]

end
end Chowla05

/- DivAverage05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

theorem split_sum_full {A : Type} [AddCommMonoid A] (n : ℕ) (F : R3 → R3 → A) :
    (∑ f ∈ countMonicBox n, ∑ a ∈ monicDivisors05 f, F a (f /ₘ a)) =
    ∑ d ∈ range (n+1), ∑ a ∈ countMonicBox d, ∑ b ∈ countMonicBox (n-d), F a b := by
  have h (f : R3) (hf : f ∈ countMonicBox n) :
      ∀ a ∈ monicDivisors05 f, a.natDegree ∈ range (n+1) := by
    obtain ⟨hm,hd⟩ := (countMonicBox_mem _ _).mp hf
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le ((natDegree_le_of_dvd
      ((mem_monicDivisors05 hm.ne_zero).mp ha).2 hm.ne_zero).trans hd.le))
  refine (sum_congr rfl (fun f hf =>
    (sum_fiberwise_of_maps_to (h f hf) (fun a => F a (f /ₘ a))).symm)).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun d hd => split_sum n d (Nat.le_of_lt_succ (mem_range.mp hd)) F

theorem tau_recur (n k : ℕ) :
    (∑ f ∈ countMonicBox n, tau f^(k+1)) ≤
      ∑ d ∈ range (n+1), (∑ a ∈ countMonicBox d, tau a^k) *
        (∑ b ∈ countMonicBox (n-d), tau b^k) := by
  simp_rw [sum_mul, mul_sum]
  rw [← split_sum_full n (fun a b => tau a^k * tau b^k)]
  refine sum_le_sum fun f hf => ?_
  have hm := ((countMonicBox_mem _ _).mp hf).1
  rw [pow_succ',show tau f * tau f^k = ∑ _a ∈ monicDivisors05 f, tau f^k by
    rw [sum_const,nsmul_eq_mul]; rfl]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha',b,rfl⟩ := (mem_monicDivisors05 hm.ne_zero).mp ha
  rw [mul_divByMonic_cancel_left _ ha',← mul_pow]
  exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul ha' (ha'.of_mul_monic_left hm)) _

theorem tau_moment (k n : ℕ) :
    (∑ f ∈ countMonicBox n, tau f^k) ≤ (3:ℝ)^n*((n:ℝ)+1)^(2^k-1:ℕ) := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, Nat.sub_self, mul_one,sum_const,nsmul_eq_mul,countMonicBox_card,
      Nat.cast_pow,Nat.cast_ofNat,le_refl]
  | succ k ih =>
    let B := ((n:ℝ)+1)^(2^k-1:ℕ)
    have h (d : ℕ) (hd : d ≤ n) :
        (∑ a ∈ countMonicBox d, tau a^k) ≤ (3:ℝ)^d * B :=
      (ih d).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hd) 1) _) (by positivity))
    refine (tau_recur n k).trans ?_
    have hb : 0 ≤ B := by unfold B; positivity
    refine le_trans (b := ∑ _d ∈ range (n+1), (3:ℝ)^n * (B*B)) ?_ ?_
    · refine sum_le_sum fun d hd => ?_
      have hn := Nat.le_of_lt_succ (mem_range.mp hd)
      refine (mul_le_mul (h d hn) (h (n-d) (Nat.sub_le _ _))
        (sum_nonneg fun b _ => pow_nonneg (tau_nonneg b) _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hn]
    · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      have hp : 2^(k+1)-1 = (2^k-1)+(2^k-1)+1 := by
        rw [pow_succ]
        have : 0 < 2^k := by positivity
        omega
      rw [hp,pow_succ,pow_add]
      unfold B
      exact le_of_eq (by ring)

end
end Chowla05

/- Katai05 -/
namespace Chowla05.Katai
open Finset
open scoped Classical ComplexConjugate

variable {α β ι : Type*}

theorem cs (S : Finset α) (f g : α → ℂ) :
    ‖∑ x ∈ S, f x*g x‖^2 ≤ (∑ x ∈ S, ‖f x‖^2)*(∑ x ∈ S, ‖g x‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S _ _

/-- Keeping the pair correlations complex until the sum over the long variable
has been taken is essential for the non-diagonal estimate. -/
theorem energy (D : Finset α) (V : Finset β) (F : α → β → ℂ) :
    (∑ v ∈ V, ‖∑ d ∈ D, F d v‖^2) ≤
      (∑ d ∈ D, ∑ v ∈ V, ‖F d v‖^2) +
        ∑ d ∈ D, ∑ e ∈ D.erase d, ‖∑ v ∈ V, F d v * conj (F e v)‖ := by
  have he (v : β) : ((‖∑ d ∈ D, F d v‖^2 : ℝ) : ℂ) =
      ∑ i ∈ D ×ˢ D, F i.1 v * conj (F i.2 v) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul, sum_product]
    simp only [mul_sum]
  have h₁ : (∑ v ∈ V, ‖∑ d ∈ D, F d v‖^2) =
      ‖∑ i ∈ D ×ˢ D, ∑ v ∈ V, F i.1 v * conj (F i.2 v)‖ := by
    have hn := @Real.norm_of_nonneg (∑ v ∈ V, ‖∑ d ∈ D, F d v‖^2)
      (sum_nonneg (fun _ _ => sq_nonneg _))
    rw [← hn, ← Complex.norm_real, Complex.ofReal_sum]
    simp_rw [he]
    rw [sum_comm]
  rw [h₁]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_product, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [← add_sum_erase _ _ hd]
  exact add_le_add ((norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => by
    simp only [norm_mul, RCLike.norm_conj, sq])) le_rfl

/-- Distribution errors can be estimated on average over all multipliers. -/
theorem insert_error (D : Finset α) (V : Finset β) (I : Finset ι)
    (ρ : α → ι → β → ℂ) (F : α → β → ℂ) :
    ‖(∑ d ∈ D, ∑ v ∈ V, F d v) -
      ∑ p ∈ I, ∑ v ∈ V, ∑ d ∈ D, ρ d p v * F d v‖^2 ≤
      (∑ d ∈ D, ∑ v ∈ V, ‖1-∑ p ∈ I, ρ d p v‖^2) *
      (∑ d ∈ D, ∑ v ∈ V, ‖F d v‖^2) := by
  have h := cs (D ×ˢ V) (fun i => 1 - ∑ p ∈ I, ρ i.1 p i.2) (fun i => F i.1 i.2)
  have hi (d : α) (v : β) : (∑ p ∈ I, ρ d p v)*F d v = ∑ p ∈ I, ρ d p v*F d v := sum_mul ..
  simp only [sum_product,sub_mul,one_mul,hi,sum_sub_distrib] at h
  rw [sum_comm (s := I) (t := V)]
  simp_rw [sum_comm (s := I) (t := D)]
  rw [sum_comm (s := V) (t := D)]
  exact h





/-- The same axis is chosen in both factors of the square. -/
theorem shared_axis (D : Finset α) (V : Finset β) (I : Finset ι)
    (b : β → ℂ) (G : ι → α → β → ℂ) :
    ‖∑ p ∈ I, ∑ v ∈ V, b v * ∑ d ∈ D, G p d v‖^2 ≤
      ((I.card : ℝ) * ∑ v ∈ V, ‖b v‖^2) *
      ((∑ p ∈ I, ∑ d ∈ D, ∑ v ∈ V, ‖G p d v‖^2) +
        ∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ D.erase d, ‖∑ v ∈ V, G p d v * conj (G p e v)‖) := by
  have h := cs (I ×ˢ V) (fun i => b i.2) (fun i => ∑ d ∈ D, G i.1 d i.2)
  simp only [sum_product] at h
  rw [sum_const,nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun v _ => sq_nonneg _)))
  exact (sum_le_sum (s := I) (fun p _ => energy D V (G p))).trans_eq sum_add_distrib
theorem insert_bound (D : Finset α) (V : Finset β) (I : Finset ι)
    (b : β → ℂ) (F : α → β → ℂ) (ρ : α → ι → β → ℂ)
    (E H B A O : ℝ)
    (hE : (∑ d ∈ D, ∑ v ∈ V, ‖1-∑ p ∈ I, ρ d p v‖^2) ≤ E)
    (hH : (∑ d ∈ D, ∑ v ∈ V, ‖b v*F d v‖^2) ≤ H)
    (hB : (∑ v ∈ V, ‖b v‖^2) ≤ B)
    (hA : (∑ p ∈ I, ∑ d ∈ D, ∑ v ∈ V, ‖ρ d p v*F d v‖^2) ≤ A)
    (hO : (∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ D.erase d,
      ‖∑ v ∈ V, (ρ d p v*F d v)*conj (ρ e p v*F e v)‖) ≤ O) :
    ‖∑ d ∈ D, ∑ v ∈ V, b v * F d v‖^2 ≤
      2*(E*H + ((I.card:ℝ)*B)*(A+O)) := by
  let S := ∑ d ∈ D, ∑ v ∈ V, b v*F d v
  let T := ∑ p ∈ I, ∑ v ∈ V, b v * ∑ d ∈ D, ρ d p v * F d v
  have hb : 0 ≤ B := le_trans (sum_nonneg (fun v _ => sq_nonneg _)) hB
  have he : 0 ≤ E := le_trans (sum_nonneg (fun d _ => sum_nonneg fun v _ => sq_nonneg _)) hE
  have herr : ‖S-T‖^2 ≤ E*H := by
    have h := insert_error D V I ρ (fun d v => b v*F d v)
    have heq (p : ι) (v : β) :
        ∑ d ∈ D, ρ d p v*(b v*F d v) = b v * ∑ d ∈ D, ρ d p v*F d v := by
      rw [mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    simp_rw [heq] at h
    exact h.trans (mul_le_mul hE hH (sum_nonneg fun d _ => sum_nonneg fun v _ => sq_nonneg _) he)
  have hmain : ‖T‖^2 ≤ ((I.card:ℝ)*B)*(A+O) := by
    refine (shared_axis D V I b (fun p d v => ρ d p v * F d v)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) (add_le_add hA hO)
      (add_nonneg (sum_nonneg fun p _ => sum_nonneg fun d _ => sum_nonneg fun v _ => sq_nonneg _)
        (sum_nonneg fun p _ => sum_nonneg fun d _ => sum_nonneg fun e _ => norm_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hb)
  have hS : ‖S‖ ≤ ‖S-T‖ + ‖T‖ := by simpa only [sub_add_cancel] using norm_add_le (S-T) T
  change ‖S‖^2 ≤ _
  linarith only [pow_le_pow_left₀ (norm_nonneg S) hS 2,herr,hmain,sq_nonneg (‖S-T‖-‖T‖)]

end Chowla05.Katai

/- Moment05 -/
namespace Chowla05.Moment
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate

noncomputable section

/-- The first row is a product d*v. The opposite row is any injective
    transformation of that product preserving the degree-n monic box. -/
structure Setup (n x N : ℕ) (D V : Finset R3) (g : R3 → R3) : Prop where
  total : N+x = n
  left : D ⊆ countMonicBox x
  right : V ⊆ countMonicBox N
  inj : Function.Injective g
  maps : ∀ f ∈ countMonicBox n, g f ∈ countMonicBox n

def mixed (n u : ℕ) : ℝ := 2*3^n*((n:ℝ)+1)^(2^u-1:ℕ)
def mass (k n : ℕ) : ℝ := mixed n (6*k+3)

variable {n x N k r z : ℕ} {D V : Finset R3} {g : R3 → R3}
  {d v : R3} {B C₀ : ℝ} {F : R3 → R3 → ℂ} {a b c ψ : R3 → ℂ} {mu : R3 → ℤ}

theorem Setup.affine {lam : ZMod 3} {h : R3}
    (hn : N+x = n) (hd : D ⊆ countMonicBox x) (hv : V ⊆ countMonicBox N)
    (hl : lam ≠ 0)
    (hg : ∀ f ∈ countMonicBox n, Polynomial.C lam*f+h ∈ countMonicBox n) :
    Setup n x N D V (fun f => Polynomial.C lam*f+h) := by
  refine ⟨hn,hd,hv,?_,hg⟩
  intro f f' he
  exact mul_left_cancel₀ (C_ne_zero.mpr hl) (add_right_cancel he)

theorem Setup.mem (s : Setup n x N D V g) (hd : d ∈ D) (hv : v ∈ V) :
    d.Monic ∧ v.Monic ∧ d*v ∈ countMonicBox n ∧ g (d*v) ∈ countMonicBox n := by
  obtain ⟨hm,hx⟩ := (countMonicBox_mem _ _).mp (s.left hd)
  obtain ⟨hm',hN⟩ := (countMonicBox_mem _ _).mp (s.right hv)
  have he : d*v ∈ countMonicBox n := (countMonicBox_mem _ _).mpr
    ⟨hm.mul hm',by rw [hm.natDegree_mul hm',hx,hN,Nat.add_comm,s.total]⟩
  exact ⟨hm,hm',he,s.maps _ he⟩

/-- Each product in the degree-n box is counted at most tau(f) times.
    This holds for arbitrary subsets of the two factor boxes. -/
theorem product_sum (s : Setup n x N D V g) (w : R3 → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∑ d ∈ D, ∑ v ∈ V, w (d*v)) ≤ ∑ f ∈ countMonicBox n, tau f * w f := by
  have ht := s.total
  calc
    _ ≤ ∑ d ∈ countMonicBox x, ∑ v ∈ countMonicBox N, w (d*v) := by
      refine (sum_le_sum (s := D) (g := fun d => ∑ v ∈ countMonicBox N, w (d*v))
        fun d _ => sum_le_sum_of_subset_of_nonneg s.right (fun _ _ _ => hw _)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg s.left (fun _ _ _ => sum_nonneg fun _ _ => hw _)
    _ = ∑ f ∈ countMonicBox n, ∑ d ∈ (monicDivisors05 f).filter
        (fun d => d.natDegree=x), w (d*(f /ₘ d)) := by
      rw [show N = n-x by omega]
      exact (split_sum n x (by omega) (fun d v => w (d*v))).symm
    _ ≤ _ := by
      refine sum_le_sum fun f hf => ?_
      have hm := ((countMonicBox_mem _ _).mp hf).1
      rw [show tau f * w f = ∑ _d ∈ monicDivisors05 f, w f by rw [sum_const,nsmul_eq_mul]; rfl]
      refine le_trans (b := ∑ _d ∈ (monicDivisors05 f).filter
        (fun d => d.natDegree=x), w f) (le_of_eq ?_) ?_
      · refine sum_congr rfl fun d hd => ?_
        obtain ⟨hd',v,rfl⟩ := (mem_monicDivisors05 hm.ne_zero).mp (mem_filter.mp hd).1
        rw [mul_divByMonic_cancel_left _ hd']
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hw _

/-- Joint moments in the two rows. No individual divisor bound is needed. -/
theorem tau_product (s : Setup n x N D V g) (i j : ℕ) :
    (∑ d ∈ D, ∑ v ∈ V, tau (d*v)^i * tau (g (d*v))^j) ≤ mixed n (i+1+j) := by
  let u := i+1+j
  have hg : (∑ f ∈ countMonicBox n, tau (g f)^u) ≤ ∑ f ∈ countMonicBox n, tau f^u := by
    calc
      _ = ∑ f ∈ (countMonicBox n).image g, tau f^u := (sum_image s.inj.injOn).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (tau_nonneg _) _)
        intro f hf
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
        exact s.maps _ ht
  refine (product_sum s (fun f => tau f^i * tau (g f)^j)
    (fun _ => mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _))).trans ?_
  calc
    _ ≤ ∑ f ∈ countMonicBox n, (tau f^u + tau (g f)^u) := by
      refine sum_le_sum fun f _ => ?_
      rw [← mul_assoc,← pow_succ']
      rcases le_total (tau (g f)) (tau f) with h | h
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) h j)
          (pow_nonneg (tau_nonneg _) _)).trans
          ((pow_add (tau f) (i+1) j).ge.trans (le_add_of_nonneg_right (pow_nonneg (tau_nonneg _) _)))
      · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _) h (i+1))
          (pow_nonneg (tau_nonneg _) _)).trans
          ((pow_add (tau (g f)) (i+1) j).ge.trans (le_add_of_nonneg_left (pow_nonneg (tau_nonneg _) _)))
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add (tau_moment u n) (hg.trans (tau_moment u n))).trans_eq ?_
      unfold mixed u
      ring

theorem hB (s : Setup n x N D V g) (hb : ∀ v ∈ V, ‖b v‖ ≤ B*tau v^k) :
    (∑ v ∈ V, ‖b v‖^2) ≤ B^2*((3:ℝ)^N*((N:ℝ)+1)^(2^(2*k)-1:ℕ)) := by
  refine le_trans (b := ∑ v ∈ V, B^2*tau v^(2*k)) (sum_le_sum ?_) ?_
  · intro v hv
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb v hv) 2
    rwa [mul_pow,← pow_mul,Nat.mul_comm k 2] at h
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg s.right
      (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans (tau_moment _ _)) (sq_nonneg _)

/-- A single input for the two diagonal estimates after reinstating, or
    dropping, the long-variable coefficient. -/
theorem squares (s : Setup n x N D V g)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B*tau (d*v)^(2*k)*tau (g (d*v))^(k+1)) :
    (∑ d ∈ D, ∑ v ∈ V, ‖F d v‖^2) ≤ B^2*mass k n := by
  have ht := tau_product s (4*k) (2*k+2)
  rw [show 4*k+1+(2*k+2) = 6*k+3 by omega] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg B))
  simp_rw [mul_sum]
  refine sum_le_sum fun d hd => sum_le_sum fun v hv => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (hF d hd v hv) 2).trans_eq ?_
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 2*k*2 = 4*k by omega,
    show (k+1)*2 = 2*k+2 by omega,mul_assoc]

theorem hH (s : Setup n x N D V g) (h₀ : 0 ≤ B)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ B*tau v^k)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B^2*tau d^k*tau (g (d*v))^(k+1)) :
    (∑ d ∈ D, ∑ v ∈ V, ‖b v*F d v‖^2) ≤ B^6*mass k n := by
  rw [show B^6 = (B^3)^2 by ring]
  refine squares (F := fun d v => b v*F d v) s ?_
  intro d hd v hv
  obtain ⟨hm,hm',_⟩ := s.mem hd hv
  have ht := tau_nonneg (d*v)
  have hg := tau_nonneg (g (d*v))
  have hd' := pow_le_pow_left₀ (tau_nonneg d) (tau_dvd hm (hm.mul hm') (dvd_mul_right d v)) k
  have hv' := pow_le_pow_left₀ (tau_nonneg v) (tau_dvd hm' (hm.mul hm') (dvd_mul_left v d)) k
  rw [norm_mul]
  refine (mul_le_mul ((hb v hv).trans (mul_le_mul_of_nonneg_left hv' h₀))
    ((hF d hd v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)) (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [two_mul k,pow_add]
  ring

theorem hA {ι : Type*} {I : Finset ι} {ρ : R3 → ι → R3 → ℂ}
    (s : Setup n x N D V g)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B^2*tau d^k*tau (g (d*v))^(k+1))
    (hρ : ∀ d ∈ D, ∀ p ∈ I, ∀ v ∈ V, ‖ρ d p v‖*(3:ℝ)^r ≤ C₀) :
    (∑ p ∈ I, ∑ d ∈ D, ∑ v ∈ V, ‖ρ d p v*F d v‖^2) ≤
      (I.card:ℝ)*((C₀/3^r)^2*(B^4*mass k n)) := by
  have hf : (∑ d ∈ D, ∑ v ∈ V, ‖F d v‖^2) ≤ B^4*mass k n := by
    rw [show B^4 = (B^2)^2 by ring]
    refine squares s ?_
    intro d hd v hv
    obtain ⟨hm,hm',_⟩ := s.mem hd hv
    have ht := (pow_le_pow_left₀ (tau_nonneg d) (tau_dvd hm (hm.mul hm')
      (dvd_mul_right d v)) k).trans
        (pow_le_pow_right₀ (one_le_tau (hm.mul hm')) (by omega : k ≤ 2*k))
    exact (hF d hd v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (pow_nonneg (tau_nonneg _) _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => le_trans ?_ (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  simp_rw [mul_sum]
  refine sum_le_sum fun d hd => sum_le_sum fun v hv => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((le_div_iff₀ (by positivity : 0 < (3:ℝ)^r)).mpr (hρ d hd p hp v hv)) _) (sq_nonneg _)

end
end Chowla05.Moment

/- PairCharge05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {α β : Type*}

theorem pair_summation [DecidableEq α] [DecidableEq β] (I : Finset α) (D : Finset β) (Z : β → ℝ)
    (E : β → β → Finset α) (F : α → β → β → ℝ)
    {X P V M R ε : ℝ}
    (hX : (D.card : ℝ) ≤ X) (hP : (I.card:ℝ) ≤ P) (hp : 0 < P)
    (hv : 0 ≤ V) (hm : 0 ≤ M) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hz : ∀ d ∈ D, 0 ≤ Z d) (hs : ∑ d ∈ D, Z d ≤ X*V*ε)
    (hE : ∀ d ∈ D, ∀ e ∈ D.erase d, ((E d e).card:ℝ) ≤ P*ε)
    (hf : ∀ d ∈ D, ∀ e ∈ D.erase d, ∀ p ∈ I,
      F p d e * P^2 ≤ V*M + (Z d + Z e + V*ε + (if p ∈ E d e then V else 0))*R) :
    (∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ D.erase d, F p d e)*P ≤ X^2*V*(M+4*ε*R) := by
  let B (d e : β) := V*M+(Z d+Z e+2*V*ε)*R
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  have hB (d : β) (hd : d ∈ D) (e : β) (he' : e ∈ D) : 0 ≤ B d e := by
    have := hz d hd
    have := hz e he'
    unfold B
    positivity
  have hrow (d : β) (hd : d ∈ D) (e : β) (he' : e ∈ D.erase d) :
      (∑ p ∈ I, F p d e)*P ≤ B d e := by
    have hz₁ := hz d hd
    have hz₂ := hz _ (mem_of_mem_erase he')
    have hcard : ((I.filter fun p => p ∈ E d e).card:ℝ) ≤ P*ε :=
      (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))).trans (hE d hd e he')
    have heq (p : α) :
        V*M+(Z d+Z e+V*ε+(if p ∈ E d e then V else 0))*R =
        V*M+(Z d+Z e+V*ε)*R+(if p ∈ E d e then V*R else 0) := by
      split <;> ring
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,← sq,sum_mul]
    refine (sum_le_sum (hf d hd e he')).trans ?_
    simp_rw [heq]
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right hP (by positivity))
      (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq ?_
    unfold B
    ring
  have htotal : (∑ d ∈ D, ∑ e ∈ D, B d e) ≤ X^2*V*(M+4*ε*R) := by
    have ht (d e : β) : B d e = (V*M+2*V*ε*R) + (Z d*R+Z e*R) := by unfold B; ring
    simp_rw [ht, sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,← sum_mul]
    have hz' : 0 ≤ ∑ d ∈ D, Z d := sum_nonneg hz
    calc
      _ = (D.card:ℝ)^2*(V*M+2*V*ε*R)+2*D.card*(∑ d ∈ D,Z d)*R := by ring
      _ ≤ X^2*(V*M+2*V*ε*R)+2*X*(X*V*ε)*R := by
        gcongr
      _ = _ := by ring
  rw [sum_comm]
  simp_rw [sum_comm (s := I),sum_mul]
  refine le_trans ?_ htotal
  refine sum_le_sum fun d hd => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset d D) (fun e he' _ => hB d hd e he'))
  exact sum_le_sum (fun e he' => by rw [← sum_mul]; exact hrow d hd e he')

variable {n N x j K : ℕ} {D V : Finset R3} {g : R3 → R3}

def badTail (V : Finset R3) (g : R3 → R3) (j : ℕ) (d : R3) : ℝ :=
  ((V.filter fun v => tailLarge j (g (d*v))).card : ℝ)

theorem divCap_tau {f : R3} (hK : Sparse.DivCap n K) (hm : f.Monic)
    (hd : f.natDegree ≤ n) : tau f ≤ K := by
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (hK f hm.ne_zero hd (n+1))
  exact fun _ h => Sparse.shortDivs_mem hm.ne_zero hd ((mem_monicDivisors05 hm.ne_zero).mp h).2


theorem badTail_sum (s : Moment.Setup n x N D V g) (hK : Sparse.DivCap (12*n) K) (j : ℕ) :
    (∑ d ∈ D, badTail V g j d) ≤ K*((n:ℝ)+1)*3^(n-j) := by
  let T := countMonicBox n
  let A := T.filter fun f => tailLarge j (g f)
  have hA : A.card ≤ (n+1)*3^(n-j) := by
    refine le_trans ?_ (tail05_card (countMonicBox_mem n) j)
    refine card_le_card_of_injOn g ?_ s.inj.injOn
    intro f hf
    obtain ⟨ht,hf'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨s.maps f ht,hf'⟩
  let w (f : R3) : ℝ := if tailLarge j (g f) then 1 else 0
  have h := Moment.product_sum s w (fun f => by unfold w; split <;> norm_num)
  have h₁ (d : R3) : badTail V g j d = ∑ v ∈ V, w (d*v) := by
    unfold badTail w
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [h₁]
  refine h.trans ?_
  have h₂ : (∑ f ∈ countMonicBox n,tau f * w f) = ∑ f ∈ A,tau f := by
    unfold A T w
    simp only [sum_filter,mul_ite,mul_one,mul_zero]
  rw [h₂]
  refine le_trans (b := ∑ _f ∈ A,(K:ℝ)) (sum_le_sum ?_) ?_
  · intro f hf
    obtain ⟨hm,hd⟩ := (countMonicBox_mem _ _).mp (mem_filter.mp hf).1
    exact divCap_tau hK hm (by omega)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hA) (Nat.cast_nonneg K : (0:ℝ) ≤ K)).trans_eq ?_
  push_cast
  ring

end
end Chowla05

/- PairError05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {n x y z r t N m k l K j : ℕ} {M L a b p : R3} {V : Finset R3}
  {ρ τ ψ c d : R3 → ℂ} {Q C : ℝ} {mu : R3 → ℤ}

def raw (ρ τ : R3 → ℂ) (X Y : R3) := ρ X * conj (τ Y)

theorem gamma_cap {f : R3} (hmu : IsMobius3 mu) (hK : Sparse.DivCap (12*n) K)
    (hf : f.Monic) (hd : f.natDegree = n) (hC : 0 ≤ C)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ C) :
    ‖gamma mu y c f‖ ≤ K*C := by
  have hτ := divCap_tau hK hf (by omega)
  unfold gamma
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ C ?_).trans ?_
  · intro M hM
    obtain ⟨hm,hy⟩ := mem_filter.mp hM
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans
      (hc _ ((mem_monicDivisors05 hf.ne_zero).mp hm).1 hy)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans hτ) hC

theorem raw_point (H : AxisRow V M a p ρ n x r t Q) (J : AxisRow V L b p τ n x r t Q)
    (hmu : IsMobius3 mu) (hK : Sparse.DivCap (12*n) K) (hC : 0 ≤ C)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ C)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ C)
    (hψ : Character ψ) (v : R3) (hv : v ∈ V) :
    ‖sample M L a b p (raw ρ τ) ψ (gamma mu y c) (gamma mu z d) v‖ ≤ Q^2*(K*C)^2 := by
  rw [sample,onAxis,raw,norm_mul,norm_mul,norm_mul,RCLike.norm_conj,hψ.2.2,mul_one,norm_mul,
    sq,sq]
  exact mul_le_mul (mul_le_mul (H.amp v hv) (J.amp v hv) (norm_nonneg _)
    ((norm_nonneg _).trans (H.amp v hv)))
    (mul_le_mul (gamma_cap hmu hK (H.shape v hv).1 (H.shape v hv).2 hC hc)
      (gamma_cap hmu hK (J.shape v hv).1 (J.shape v hv).2 hC hd)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_self_nonneg _)

def discarded (V : Finset R3) (M L a b p : R3) (r j : ℕ) :=
  pairBad V M L a b p r ∪ (V.filter fun v => tailLarge j (M*v+a)) ∪
    (V.filter fun v => tailLarge j (L*v+b))


theorem discard_point (H : AxisRow V M a p ρ n x r t Q) (J : AxisRow V L b p τ n x r t Q)
    (v : R3) (hv : v ∈ V) (j : ℕ) :
    ‖sample M L a b p (raw ρ τ) ψ (gamma mu y c) (gamma mu z d) v -
      sample M L a b p (guarded M L p r ρ τ) ψ (cutGamma mu y j c) (cutGamma mu z j d) v‖ ≤
    if v ∈ discarded V M L a b p r j then
      ‖sample M L a b p (raw ρ τ) ψ (gamma mu y c) (gamma mu z d) v‖ else 0 := by
  by_cases hρ : ρ (W (M*p) (M*v+a)) = 0
  · simp [sample,onAxis,raw,guarded,hρ]
  by_cases hτ : τ (W (L*p) (L*v+b)) = 0
  · simp [sample,onAxis,raw,guarded,hτ]
  have hz := (H.support v hv hρ).2.2.1
  have hy := (J.support v hv hτ).2.2.1
  by_cases hh : CleanPair M L p r (W (M*p) (M*v+a)) (W (L*p) (L*v+b)) <;>
    by_cases h₁ : tailLarge j (M*v+a) <;> by_cases h₂ : tailLarge j (L*v+b) <;>
    simp [sample,onAxis,raw,guarded,cutGamma,discarded,pairBad,hv,hz,hy,hh,h₁,h₂]
theorem discard_bound (H : AxisRow V M a p ρ n x r t Q) (J : AxisRow V L b p τ n x r t Q)
    (hmu : IsMobius3 mu) (hK : Sparse.DivCap (12*n) K) (hC : 0 ≤ C)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ C)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ C) (hψ : Character ψ) (j : ℕ) :
    ‖∑ v ∈ V, sample M L a b p (raw ρ τ) ψ (gamma mu y c) (gamma mu z d) v‖ ≤
    ‖∑ v ∈ V, sample M L a b p (guarded M L p r ρ τ) ψ
        (cutGamma mu y j c) (cutGamma mu z j d) v‖ +
      (discarded V M L a b p r j).card * (Q^2*(K*C)^2) := by
  apply sub_le_iff_le_add'.mp
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ v ∈ V, if v ∈ discarded V M L a b p r j then
    ‖sample M L a b p (raw ρ τ) ψ (gamma mu y c) (gamma mu z d) v‖ else 0)
    (sum_le_sum (fun v hv => discard_point H J v hv j)) ?_
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ _ (fun v hv =>
    raw_point H J hmu hK hC hc hd hψ v (mem_filter.mp hv).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2)))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end
end Chowla05

/- PairRaw05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

def pairLoss (K : ℕ) (C T : ℝ) := (T*C)^2 * (K*T)^2

theorem scaled_sample {X Y W D V Z ε T C P G L S : ℝ}
    (hV : 0 ≤ V)
    (hG : 0 < G) (hS : 0 ≤ S)
    (hP : 0 < P)
    (h₁ : X ≤ Y + D*((C/P)^2*S))
    (h₂ : Y*G ≤ L*(V*((C/P)^2*W)))
    (h₃ : L*(T*C)^2*W ≤ ε*G)
    (h₄ : D ≤ Z) :
    T^2*X*P^2 ≤ V*ε + Z*((T*C)^2*S) := by
  have hmain : T^2*Y*P^2 ≤ V*ε := by
    apply le_of_mul_le_mul_right _ hG
    calc
      _ = (T*P)^2*(Y*G) := by ring
      _ ≤ (T*P)^2*(L*(V*((C/P)^2*W))) :=
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = V*(L*(T*C)^2*W) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₃ hV).trans_eq (by ring)
  calc
    _ ≤ T^2*(Y+D*((C/P)^2*S))*P^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) (sq_nonneg _)
    _ = T^2*Y*P^2+D*((T*C)^2*S) := by field_simp
    _ ≤ _ := add_le_add hmain (mul_le_mul_of_nonneg_right h₄ (mul_nonneg (sq_nonneg _) hS))

variable {n x z r t N m k l K j : ℕ} {M L h p : R3} {V : Finset R3}
  {ρ τ ψ c d : R3 → ℂ} {C T ε : ℝ} {mu : R3 → ℤ}

structure PairRate (n x z r t N m k l K j : ℕ) (C T ε : ℝ) : Prop where
  R : PairBudget n x z z r t m k l
  hK : Sparse.DivCap (12*n) K
  hx : 6*x ≤ n
  hN : N+x = n
  hNr : 4*r ≤ N
  hj : 6*j ≤ r/10
  hlen : r+3*(6*j+m) ≤ N
  hC : 0 ≤ C
  hT : 0 < T
  hε : 0 ≤ ε
  hprice : 3^(12*j)*(T*C)^2*pairCost z z k l K T ≤ ε*3^(m/Sparse.fixedDen l (k+1))
  hbad : ((2*(r/2+1)+4*n:ℕ):ℝ) ≤ ε*3^(r/10-1)
  haxis : (4:ℝ)*n ≤ 3^r*ε
  htail : K*((n:ℝ)+1)*3^(n-j) ≤ 3^x*3^N*ε

def exceptionCount (V : Finset R3) (M h : R3) (j : ℕ) : ℝ :=
  ((V.filter fun v => tailLarge j (M*v+h)).card:ℝ)

theorem PairRate.discarded_card (B : PairRate n x z r t N m k l K j C T ε)
    (hV : Box V N) (hM : M.natDegree = x) (hL : L.natDegree = x)
    (hi : Irreducible p) (hp : p.natDegree = r) (hh : h.natDegree ≤ n)
    (hgood : ¬ p ∣ M*L*(M*h-L*h)) :
    ((discarded V M L h h p r j).card:ℝ) ≤
    exceptionCount V M h j + exceptionCount V L h j + V.card*ε := by
  have hD : (W (p*(M*L)) (M*h-L*h)).natDegree ≤ 4*n := by
    have h₁ := natDegree_sub_le_of_le (natDegree_mul_le_of_le hM.le hh)
      (natDegree_mul_le_of_le hL.le hh)
    rw [max_self] at h₁
    have := B.hx
    have := B.R.hrn
    exact (axis_det_degree p M L _).trans (by omega)
  have ht := pairBad_card hV hp B.R.hr B.hNr (axis_det_ne_zero hi hgood) hD
  have h₀ : ((pairBad V M L h h p r).card:ℝ) ≤ V.card*ε := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^(r/10-1))
    refine le_trans (b := ((2*(r/2+1)+4*n:ℕ):ℝ) * V.card) (by exact_mod_cast ht) ?_
    exact (mul_le_mul_of_nonneg_right B.hbad (Nat.cast_nonneg _)).trans_eq (by ring)
  have hc : (discarded V M L h h p r j).card ≤ (pairBad V M L h h p r).card +
      (V.filter fun v => tailLarge j (M*v+h)).card + (V.filter fun v => tailLarge j (L*v+h)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  unfold exceptionCount
  rw [Nat.cast_add,Nat.cast_add]
  linarith



theorem PairRate.bound (B : PairRate n x z r t N m k l K j C T ε)
    (H : AxisRow V M h p ρ n x r t (C/3^r)) (J : AxisRow V L h p τ n x r t (C/3^r))
    (hV : Box V N) (hi : Irreducible p) (hp : p.natDegree = r) (hh : h.natDegree ≤ n)
    (hmu : IsMobius3 mu)
    (hc : ∀ M : R3, M.Monic → M.natDegree = z → ‖c M‖ ≤ T)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ T)
    (hψ : Character ψ) :
    T^2 * ‖∑ v ∈ V, sample M L h h p (raw ρ τ) ψ (gamma mu z c) (gamma mu z d) v‖ *
      ((3:ℝ)^r)^2 ≤ V.card*ε +
      (exceptionCount V M h j + exceptionCount V L h j + V.card*ε +
        (if p ∣ M*L*(M*h-L*h) then (V.card:ℝ) else 0))*pairLoss K C T := by
  have hε := B.hε
  have hT := B.hT
  by_cases ha : p ∣ M*L*(M*h-L*h)
  · rw [ite_eq_left ha]
    have hl : 0 ≤ pairLoss K C T := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine le_trans (b := V.card*pairLoss K C T) ?_
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (by unfold exceptionCount; positivity)) hl).trans (le_add_of_nonneg_left (by positivity)))
    have h₀ := (norm_sum_le _ _).trans (sum_le_card_nsmul V _ _
      (raw_point H J hmu B.hK hT.le hc hd hψ))
    rw [nsmul_eq_mul] at h₀
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    unfold pairLoss
    field_simp
  · rw [ite_eq_right ha,add_zero]
    have hl := sample_estimate B.R (H.pair J hi hp (by have := B.R.hr; omega)) hV
      hmu B.hK hT (sq_nonneg _) hc hd B.hj B.hlen hψ
    refine scaled_sample (Nat.cast_nonneg _) (by positivity) (sq_nonneg _) (by positivity)
      (discard_bound H J hmu B.hK hT.le hc hd hψ j) hl B.hprice ?_
    exact B.discarded_card hV H.deg J.deg hi hp hh ha

end
end Chowla05



namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {n x z r t N m k l K j u : ℕ} {D E h p : R3} {S V : Finset R3}
  {a ψ c : R3 → ℂ} {C₀ T ε : ℝ} {mu : R3 → ℤ} {lam : ZMod 3}
  {w : R3 → R3 → R3 → ℂ}

def slope (lam : ZMod 3) (D : R3) := C lam*D
def shift (lam : ZMod 3) (h f : R3) := C lam*f+h
def multiplier (lam : ZMod 3) (h : R3) (a ψ : R3 → ℂ) (mu : R3 → ℤ)
    (z : ℕ) (c : R3 → ℂ) (D v : R3) :=
  a D*ψ (D*v)*gamma mu z c (shift lam h (D*v))

def axisFactor (lam : ZMod 3) (h : R3) (w : R3 → R3 → R3 → ℂ) (D p v : R3) :=
  w D p (W (slope lam D*p) (slope lam D*v+h))

def axisTrouble (r : ℕ) (lam : ZMod 3) (h D E : R3) :=
  (primePool3 r).filter fun p =>
    p ∣ slope lam D*slope lam E*(slope lam D*h-slope lam E*h)

theorem pool_upper (r : ℕ) : (primePool3 r).card ≤ 3^r := by
  refine (card_le_card ?_).trans_eq (countMonicBox_card r)
  intro p hp
  exact (countMonicBox_mem _ _).mpr ⟨(primePool3_spec _ _ hp).1,(primePool3_spec _ _ hp).2.2⟩

theorem axisTrouble_count (hl : lam ≠ 0) (hh : h ≠ 0) (hh' : h.natDegree ≤ n)
    (hd : D ∈ countMonicBox x) (he : E ∈ countMonicBox x) (hne : E ≠ D)
    (hx : x ≤ n) (hr : 0 < r) : (axisTrouble r lam h D E).card ≤ 4*n := by
  obtain ⟨hm,hx₁⟩ := (countMonicBox_mem _ _).mp hd
  obtain ⟨hm',hx₂⟩ := (countMonicBox_mem _ _).mp he
  have hd' : slope lam D ≠ 0 := mul_ne_zero (C_ne_zero.mpr hl) hm.ne_zero
  have he' : slope lam E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hl) hm'.ne_zero
  have ha : slope lam D*h-slope lam E*h ≠ 0 := by
    intro h₀
    exact hne (mul_left_cancel₀ (C_ne_zero.mpr hl)
      (mul_right_cancel₀ hh (sub_eq_zero.mp h₀).symm))
  refine (axis_card_le hr (mul_ne_zero (mul_ne_zero hd' he') ha)
    (fun p hp => primePool3_spec r p (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2)).trans ?_
  refine (Nat.div_le_self _ _).trans ?_
  have h₁ : (slope lam D).natDegree ≤ n := by rw [slope,natDegree_C_mul hl,hx₁]; exact hx
  have h₂ : (slope lam E).natDegree ≤ n := by rw [slope,natDegree_C_mul hl,hx₂]; exact hx
  exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h₁ h₂)
    (natDegree_sub_le_of_le (natDegree_mul_le_of_le h₁ hh')
      (natDegree_mul_le_of_le h₂ hh'))).trans (by omega)

theorem pair_phase (hψ : Character ψ) (D E : R3) :
    Character (fun v => ψ (D*v)*conj (ψ (E*v))) := by
  unfold Character at *
  refine ⟨by simp [hψ.1],fun v u => ?_,fun v => ?_⟩
  · simp only [mul_add,hψ.2.1,map_mul]
    ring
  · rw [norm_mul,RCLike.norm_conj,hψ.2.2,hψ.2.2,one_mul]

theorem gamma_conj (mu : R3 → ℤ) (z : ℕ) (c : R3 → ℂ) (f : R3) :
    conj (gamma mu z c f) = gamma mu z (fun M => conj (c M)) f := by
  simp only [gamma,map_sum,map_mul,map_intCast]

theorem correlation_eq (lam : ZMod 3) (h : R3) (w : R3 → R3 → R3 → ℂ)
    (a ψ : R3 → ℂ) (mu : R3 → ℤ) (z : ℕ) (c : R3 → ℂ) (p D E : R3) (V : Finset R3) :
    (∑ v ∈ V, (axisFactor lam h w D p v * multiplier lam h a ψ mu z c D v) *
      conj (axisFactor lam h w E p v * multiplier lam h a ψ mu z c E v)) =
    (a D*conj (a E)) * ∑ v ∈ V, sample (slope lam D) (slope lam E) h h p
      (raw (w D p) (w E p)) (fun v => ψ (D*v)*conj (ψ (E*v)))
      (gamma mu z c) (gamma mu z (fun M => conj (c M))) v := by
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have ht (f : R3) : shift lam h (f*v) = slope lam f*v+h := by rw [shift,slope,mul_assoc]
  simp only [sample,onAxis,raw,axisFactor,multiplier,map_mul,gamma_conj,ht]
  ring


set_option maxHeartbeats 800000 in
theorem off_diagonal (B : PairRate n x z r t N m k l K j C₀ T ε)
    (s : Moment.Setup n x N S V (shift lam h)) (hV : Box V N)
    (hl : lam ≠ 0) (hh : h ≠ 0) (hh' : h.natDegree ≤ n)
    (ha : ∀ D ∈ S, ‖a D‖ ≤ T)
    (hc : ∀ M : R3, M.Monic → M.natDegree = z → ‖c M‖ ≤ T)
    (hψ : Character ψ) (hmu : IsMobius3 mu)
    (hrows : ∀ D ∈ S, ∀ p ∈ primePool3 r,
      AxisRow V (slope lam D) h p (w D p) n x r t (C₀/3^r))
    (hloss : ε + 4*ε*pairLoss K C₀ T ≤ ((3:ℝ)^u)⁻¹) :
    (∑ p ∈ primePool3 r, ∑ D ∈ S, ∑ E ∈ S.erase D,
      ‖∑ v ∈ V, (axisFactor lam h w D p v * multiplier lam h a ψ mu z c D v) *
        conj (axisFactor lam h w E p v * multiplier lam h a ψ mu z c E v)‖) * 3^r ≤
        3^(n+x)*((3:ℝ)^u)⁻¹ := by
  have hT := B.hT
  have he := B.hε
  have hx : (S.card:ℝ) ≤ 3^x := by
    exact_mod_cast (card_le_card s.left).trans_eq (countMonicBox_card x)
  have hp : ((primePool3 r).card:ℝ) ≤ 3^r := by exact_mod_cast pool_upper r
  have hv : (V.card:ℝ) = 3^N := by exact_mod_cast monicBoxCard hV
  have hZ (D : R3) : badTail V (shift lam h) j D = exceptionCount V (slope lam D) h j := by
    unfold badTail exceptionCount
    apply congrArg (fun A : Finset R3 => (A.card:ℝ))
    ext v
    simp only [mem_filter,slope,shift,mul_assoc]
    exact Finset.mem_filter
  have hz := (badTail_sum s B.hK j).trans B.htail
  have hf (D : R3) (hD : D ∈ S) (E : R3) (hE : E ∈ S.erase D) (p : R3)
      (hpi : p ∈ primePool3 r) :
      ‖∑ v ∈ V, (axisFactor lam h w D p v * multiplier lam h a ψ mu z c D v) *
        conj (axisFactor lam h w E p v * multiplier lam h a ψ mu z c E v)‖ * ((3:ℝ)^r)^2 ≤
        3^N * ε + (badTail V (shift lam h) j D + badTail V (shift lam h) j E + 3^N * ε +
        (if p ∈ axisTrouble r lam h D E then (3:ℝ)^N else 0)) * pairLoss K C₀ T := by
    obtain ⟨_,hi,hr⟩ := primePool3_spec r p hpi
    have hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖conj (c M)‖ ≤ T :=
      fun M hm heq => by rw [RCLike.norm_conj]; exact hc M hm heq
    have hE' := mem_of_mem_erase hE
    have hpair := B.bound (hrows D hD p hpi) (hrows E hE' p hpi) hV hi hr hh'
      hmu hc hd (pair_phase hψ D E)
    rw [correlation_eq,norm_mul,norm_mul,RCLike.norm_conj,hZ,hZ]
    rw [hv] at hpair
    simp only [axisTrouble,mem_filter,hpi,true_and]
    have hh₁ : ‖a D‖ * ‖a E‖ ≤ T^2 :=
      (mul_le_mul (ha _ hD) (ha _ hE') (norm_nonneg _) hT.le).trans_eq (sq T).symm
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh₁ (norm_nonneg _))
      (sq_nonneg _)).trans hpair

  have hb (D : R3) (hd : D ∈ S) (E : R3) (hE : E ∈ S.erase D) :
      ((axisTrouble r lam h D E).card:ℝ) ≤ 3^r*ε := by
    refine le_trans ?_ B.haxis
    exact_mod_cast axisTrouble_count hl hh hh' (s.left hd) (s.left (mem_of_mem_erase hE))
      (mem_erase.mp hE).1 (by have := B.hx; omega) (by have := B.R.hr; omega)
  refine (pair_summation (primePool3 r) S (badTail V (shift lam h) j) (axisTrouble r lam h)
    _ hx hp (by positivity) (by positivity) he
    (show 0 ≤ pairLoss K C₀ T from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    he (fun _ _ => Nat.cast_nonneg _) hz hb hf).trans ?_
  rw [← pow_mul,← pow_add,show x*2+N = n+x by have := B.hN; omega]
  exact mul_le_mul_of_nonneg_left hloss (by positivity)

end
end Chowla05

/- SingleLongDef -/
namespace Chowla05.Single
open Chowla02 Polynomial Finset

structure PrimeParams (n x z N r m t u : ℕ) : Prop where
  total : N+x = n
  large : n ≤ 8*x
  tiny : 1000*z ≤ n
  margin : 6*x+4*z+1000*r ≤ n
  shift : N ≤ 3*m+r
  round : 3*m+r ≤ N+2
  long : t = 2*m+(2*x+2*z-m)+10*r
  pos : 1 ≤ u
  small : 10000*u ≤ r
  price : cost n r ≤ 3^u
  div : Sparse.DivCap (12*n) (3^u)

structure Cert (n r t : ℕ) (D a : R3) (S : Finset R3) (ρ : R3 → R3 → ℂ) : Prop where
  amp : ∀ V ∈ S, ∀ p ∈ primePool3 r,
    ‖ρ p (W (D*p) (D*V+a))‖ * 3^r ≤ (cost n r : ℝ)
  support : ∀ V ∈ S, ∀ p ∈ primePool3 r, ρ p (W (D*p) (D*V+a)) ≠ 0 →
    ¬p ∣ D*a ∧ (¬p ∣ W (D*p) (D*V+a)) ∧ W (D*p) (D*V+a) ≠ 0 ∧
      Witness r t D (W (D*p) (D*V+a))

theorem Control.cert {n r t u : ℕ} {D a : R3} {S : Finset R3} {ρ : R3 → R3 → ℂ}
    (h : Control n r t u D a S ρ) : Cert n r t D a S ρ := ⟨h.amp,h.support⟩

def LongCover : Prop :=
  ∀ {n x z N r m t u : ℕ}, PrimeParams n x z N r m t u → ∀ {a : R3} {J S : Finset R3},
    (∀ D ∈ J, D.Monic ∧ D.natDegree = x ∧ Irreducible D ∧ IsCoprime D a) →
    a ≠ 0 → a.natDegree ≤ n → Box S N →
    ∃ w : R3 → R3 → R3 → ℂ, (∀ D ∈ J, Cert n r t D a S (w D)) ∧
      (∑ D ∈ J, ∑ V ∈ S, ‖1 - ∑ p ∈ primePool3 r,
        w D p (W (D*p) (D*V+a))‖^2) ≤ (3:ℝ)^n * (((3:ℝ)^u)⁻¹)^2

end Chowla05.Single

/- MomentGamma05 -/
namespace Chowla05.Moment
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n x N k z : ℕ} {D V : Finset R3} {g : R3 → R3} {B : ℝ}
  {a c ψ : R3 → ℂ} {mu : R3 → ℤ}
theorem gamma_bound {f : R3} (hmu : IsMobius3 mu) (hf : f.Monic) (h₀ : 0 ≤ B)
    (hc : ∀ M : R3, M.Monic → M.natDegree=z → ‖c M‖ ≤ B*tau M^k) :
    ‖gamma mu z c f‖ ≤ B*tau f^(k+1) := by
  unfold gamma
  refine (norm_sum_le _ _).trans ?_
  have hcard := card_le_card (filter_subset (fun M : R3 => M.natDegree=z) (monicDivisors05 f))
  refine le_trans (b := ∑ _M ∈ (monicDivisors05 f).filter (fun M => M.natDegree=z), B*tau f^k)
    (sum_le_sum ?_) ?_
  · intro M hM
    obtain ⟨h,hd⟩ := mem_filter.mp hM
    obtain ⟨hm,hf'⟩ := (mem_monicDivisors05 hf.ne_zero).mp h
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans ((hc _ hm hd).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) (tau_dvd hm hf hf') _) h₀))
  · rw [sum_const,nsmul_eq_mul]
    have ht := tau_nonneg f
    refine (mul_le_mul_of_nonneg_right (show (_:ℝ) ≤ tau f from Nat.cast_le.mpr hcard)
      (by positivity : 0 ≤ B*tau f^k)).trans_eq ?_
    rw [pow_succ]
    ring

theorem F_bound (s : Setup n x N D V g) (hmu : IsMobius3 mu) (h₀ : 0 ≤ B)
    (ha : ∀ d ∈ D, ‖a d‖ ≤ B*tau d^k)
    (hc : ∀ M : R3, M.Monic → M.natDegree=z → ‖c M‖ ≤ B*tau M^k)
    (hψ : ∀ f : R3, ‖ψ f‖ ≤ 1) :
    ∀ d ∈ D, ∀ v ∈ V, ‖a d*ψ (d*v)*gamma mu z c (g (d*v))‖ ≤
      B^2*tau d^k*tau (g (d*v))^(k+1) := by
  intro d hd v hv
  have hm := ((countMonicBox_mem _ _).mp (s.mem hd hv).2.2.2).1
  have ht := tau_nonneg d
  rw [norm_mul,norm_mul]
  refine (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hψ _)).trans (ha _ hd))
    (gamma_bound hmu hm h₀ hc) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end
end Chowla05.Moment


namespace Chowla05.Moment
open Chowla02 Finset
open scoped Classical ComplexConjugate

variable {n x N k r : ℕ} {D V : Finset R3} {g : R3 → R3} {B C₀ E O : ℝ}
  {b : R3 → ℂ} {F : R3 → R3 → ℂ} {ι : Type*} {I : Finset ι} {ρ : R3 → ι → R3 → ℂ}

/-- After Cauchy the two powers of the axis count cancel against the
    amplitude in the diagonal. The off-diagonal remains a complex correlation. -/
theorem insert_estimate (s : Setup n x N D V g) (h₀ : 0 ≤ B)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ B*tau v^k)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B^2*tau d^k*tau (g (d*v))^(k+1))
    (hρ : ∀ d ∈ D, ∀ p ∈ I, ∀ v ∈ V, ‖ρ d p v‖*(3:ℝ)^r ≤ C₀)
    (hcard : I.card ≤ 3^r)
    (hE : (∑ d ∈ D, ∑ v ∈ V, ‖1-∑ p ∈ I, ρ d p v‖^2) ≤ E)
    (hO : (∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ D.erase d,
      ‖∑ v ∈ V, (ρ d p v*F d v)*conj (ρ e p v*F e v)‖) ≤ O) :
    ‖∑ d ∈ D, ∑ v ∈ V, b v*F d v‖^2 ≤
      2*(E*(B^6*mass k n) + (B^2*(3^N*((N:ℝ)+1)^(2^(2*k)-1:ℕ))) *
        (C₀^2*(B^4*mass k n)+(I.card:ℝ)*O)) := by
  have hO' (inst : DecidableEq R3) : (∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ @Finset.erase R3 inst D d,
      ‖∑ v ∈ V, (ρ d p v*F d v)*conj (ρ e p v*F e v)‖) ≤ O := by
    refine le_trans (le_of_eq ?_) hO
    refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => sum_congr ?_ fun _ _ => rfl
    congr 1
    exact Subsingleton.elim _ _
  refine (Katai.insert_bound D V I b F ρ _ _ _ _ _ hE (hH s h₀ hb hF) (hB s hb)
    (hA s hF hρ) (hO' _)).trans ?_
  have hc : (I.card:ℝ) ≤ 3^r := by exact_mod_cast hcard
  have hm : 0 ≤ mass k n := by unfold mass mixed; positivity
  have hi : (I.card:ℝ)^2*((C₀/3^r)^2*(B^4*mass k n)) ≤ C₀^2*(B^4*mass k n) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
      (by positivity : 0 ≤ (C₀/3^r)^2*(B^4*mass k n))).trans_eq ?_
    rw [← mul_assoc,← mul_pow,mul_div_cancel₀ C₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  refine le_trans (b := B^2*(3^N*((N:ℝ)+1)^(2^(2*k)-1:ℕ)) *
    ((I.card:ℝ)^2*((C₀/3^r)^2*(B^4*mass k n))+(I.card:ℝ)*O)) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity)

end Chowla05.Moment


namespace Chowla05.Moment

open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate

noncomputable section

def exponent (k H : ℕ) := 8*H + (2^(2*k)-1) + (2^(6*k+3)-1) + 2
def threshold (k H J : ℕ) := 2*(exponent k H+J+1)+2
def decay (x u : ℕ) : ℝ := ((3:ℝ)^(x/2))⁻¹ + ((3:ℝ)^(u/2))⁻¹

variable {n x N k r H u J : ℕ} {T B C₀ E O : ℝ}

private theorem inv_half (a : ℕ) :
    ((3:ℝ)^a)⁻¹ ≤ (((3:ℝ)^(a/2))⁻¹)^2 := by
  rw [inv_pow,← pow_mul]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : a/2*2 ≤ a))

private theorem absorb_core {L R M Z X U W Q e : ℝ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hM : 1 ≤ M)
    (_hZ : 0 < Z) (hX : 0 < X) (hU : 1 ≤ U) (_hW : 0 < W)
    (hWX : W*X = Z) (hQ : L^8*R*M = Q)
    (hex : X⁻¹ ≤ e^2) (heu : U⁻¹ ≤ e^2)
    (h : T^2 ≤ 2*(Z*(U⁻¹)^2*(L^6*(2*Z*M)) +
      L^2*(W*R)*(L^2*(L^4*(2*Z*M))+(Z*X)*U⁻¹))) :
    T^2 ≤ 10*Q*e^2*Z^2 := by
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hq : 0 < Q := hQ ▸ (by positivity : 0 < L^8*R*M)
  have ha : L^6*M ≤ Q := by
    rw [← hQ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hL (by decide : 6 ≤ 8)).trans
      (le_mul_of_one_le_right (by positivity) hR)) hm.le
  have hb : L^2*R ≤ Q := by
    rw [← hQ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 2 ≤ 8)) hr.le).trans
      (le_mul_of_one_le_right (by positivity) hM)
  have hh : (U⁻¹)^2 ≤ e^2 := by
    rw [sq]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hU)).trans heu
  have hw : W*Z = X⁻¹*Z^2 := by
    apply (mul_right_cancel₀ hX.ne')
    rw [mul_right_comm W, hWX, mul_right_comm (X⁻¹), inv_mul_cancel₀ hX.ne',one_mul,sq]
  have hw' : W*(Z*X) = Z^2 := by rw [mul_comm Z X,← mul_assoc,hWX,sq]
  refine h.trans ?_
  calc
    _ = 2*(2*((L^6*M)*(U⁻¹)^2)*Z^2 +
        (2*(L^8*R*M)*(W*Z)+(L^2*R)*U⁻¹*(W*(Z*X)))) := by ring
    _ ≤ 2*(2*(Q*e^2)*Z^2 + (2*Q*(e^2*Z^2)+Q*e^2*Z^2)) := by
      rw [hw,hw',hQ]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (add_le_add ?_ ?_)) (by norm_num)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul ha hh (sq_nonneg _) hq.le) (by norm_num))
          (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hex (sq_nonneg _))
          (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul hb heu (by positivity) hq.le) (sq_nonneg _)
    _ = _ := by ring

/-- Absorb all polynomial losses in a single exponent depending on k,H.
    E is the squared insertion error and O is the off-diagonal bound. -/
theorem absorb {i : ℕ} (hn : 1 ≤ n) (ht : N+x=n)
    (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hO₀ : 0 ≤ O)
    (hB : B ≤ ((n:ℝ)+1)^H) (hC : C₀ ≤ ((n:ℝ)+1)^H)
    (hi : i ≤ 3^r)
    (hE : E ≤ 3^n*(((3:ℝ)^u)⁻¹)^2)
    (hO : O*3^r ≤ 3^(n+x)*((3:ℝ)^u)⁻¹)
    (h : T^2 ≤ 2*(E*(B^6*mass k n) + (B^2*(3^N*((N:ℝ)+1)^(2^(2*k)-1:ℕ))) *
        (C₀^2*(B^4*mass k n)+(i:ℝ)*O))) :
    T / 3^n ≤ ((n:ℝ)+1)^exponent k H * decay x u := by
  let P := (n:ℝ)+1
  let q := 8*H + (2^(2*k)-1) + (2^(6*k+3)-1)
  have hp : 2 ≤ P := by unfold P; exact_mod_cast (by omega : 2 ≤ n+1)
  have hp₁ : 1 ≤ P := le_trans (by norm_num : (1:ℝ) ≤ 2) hp
  have hp₀ : 0 < P := lt_of_lt_of_le zero_lt_one hp₁
  have hx : ((3:ℝ)^x)⁻¹ ≤ (decay x u)^2 := by
    unfold decay
    exact (inv_half x).trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
  have hu : ((3:ℝ)^u)⁻¹ ≤ (decay x u)^2 := by
    unfold decay
    exact (inv_half u).trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _)
  have hio : (i:ℝ)*O ≤ (3^n*3^x)*((3:ℝ)^u)⁻¹ := by
    rw [← pow_add,mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hi : (i:ℝ) ≤ 3^r) hO₀).trans hO
  have hpn : (N:ℝ)+1 ≤ P := by unfold P; exact_mod_cast (by omega : N+1 ≤ n+1)
  have hm : 0 ≤ mass k n := by unfold mass mixed; positivity
  have hq : (P^H)^8*P^(2^(2*k)-1:ℕ)*P^(2^(6*k+3)-1:ℕ) = P^q := by
    rw [← pow_mul,← pow_add,← pow_add,Nat.mul_comm H 8]
  have he : T^2 ≤ 10*P^q*(decay x u)^2*(3^n)^2 := by
    refine absorb_core (one_le_pow₀ hp₁) (one_le_pow₀ hp₁) (one_le_pow₀ hp₁)
      (by positivity) (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
      (by positivity : 0 < (3:ℝ)^N) (by rw [← pow_add,ht]) hq hx hu ?_
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · exact mul_le_mul hE (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₀ hB 6) hm)
        (by positivity) (by positivity)
    · refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hB₀ hB 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpn _) (by positivity))
        (by positivity) (by positivity)) (add_le_add ?_ hio) (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hC₀ hC 2)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₀ hB 4) hm)
        (by positivity) (by positivity)
  have h10 : 10*P^q ≤ (P^(q+2))^2 := by
    have h4 : 10 ≤ P^4 := (by norm_num : (10:ℝ) ≤ 2^4).trans
      (pow_le_pow_left₀ (by norm_num) hp _)
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ P^q)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hp₁ (by omega)
  have he₀ : 0 ≤ decay x u := by unfold decay; positivity
  apply (div_le_iff₀ (by positivity : 0 < (3:ℝ)^n)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h10 (sq_nonneg _)) (sq_nonneg _))

end
end Chowla05.Moment


namespace Chowla05.Moment
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate

variable {n x N k r H u J : ℕ} {D V : Finset R3} {g : R3 → R3} {B C₀ E O : ℝ}
  {b : R3 → ℂ} {F : R3 → R3 → ℂ} {ι : Type*} {I : Finset ι} {ρ : R3 → ι → R3 → ℂ}

private theorem zero_degree (s : Setup 0 x N D V g)
    (h₀ : 0 ≤ B) (h₁ : B ≤ 1)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ B*tau v^k)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B^2*tau d^k*tau (g (d*v))^(k+1)) :
    ‖∑ d ∈ D, ∑ v ∈ V, b v*F d v‖ ≤ 1 := by
  have mul_one_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a*b ≤ 1 :=
    (mul_le_of_le_one_left hb ha).trans hb'
  have hz := s.total
  have ht (i : ℕ) (f : R3) (hf : f ∈ countMonicBox 0) : tau f^i ≤ 1 := by
    refine (single_le_sum (f := fun f => tau f^i) (fun f _ => pow_nonneg (tau_nonneg f) _) hf).trans ?_
    simpa using tau_moment i 0
  have hd : D ⊆ countMonicBox 0 := (by omega : x = 0) ▸ s.left
  have hv : V ⊆ countMonicBox 0 := (by omega : N = 0) ▸ s.right
  have hc : (D.card:ℝ) ≤ 1 := by
    have h : D.card ≤ 1 := (card_le_card hd).trans_eq (by rw [countMonicBox_card,pow_zero])
    exact_mod_cast h
  have hc' : (V.card:ℝ) ≤ 1 := by
    have h : V.card ≤ 1 := (card_le_card hv).trans_eq (by rw [countMonicBox_card,pow_zero])
    exact_mod_cast h
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _d ∈ D, (1:ℝ)) (sum_le_sum ?_) ?_)
  · intro d hD
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _v ∈ V, (1:ℝ)) (sum_le_sum ?_) ?_)
    · intro v hV
      rw [norm_mul]
      have hu := (hb v hV).trans (mul_one_bound h₁ (pow_nonneg (tau_nonneg _) _) (ht k _ (hv hV)))
      refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((hF d hD v hV).trans ?_)
      exact mul_one_bound (mul_one_bound (pow_le_one₀ h₀ h₁) (pow_nonneg (tau_nonneg _) _)
        (ht k _ (hd hD))) (pow_nonneg (tau_nonneg _) _) (ht _ _ (s.mem hD hV).2.2.2)
    · rwa [sum_const,nsmul_eq_mul,mul_one]
  · rwa [sum_const,nsmul_eq_mul,mul_one]

/-- A normalized single-row bound after inserting the common axis. All
    exponents are natural, including the two floors in the decay factor. -/
theorem bound (s : Setup n x N D V g) (h₀ : 0 ≤ B)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ B*tau v^k)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B^2*tau d^k*tau (g (d*v))^(k+1))
    (hρ : ∀ d ∈ D, ∀ p ∈ I, ∀ v ∈ V, ‖ρ d p v‖*(3:ℝ)^r ≤ C₀)
    (hcard : I.card ≤ 3^r)
    (hE : (∑ d ∈ D, ∑ v ∈ V, ‖1-∑ p ∈ I, ρ d p v‖^2) ≤ E)
    (hO : (∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ D.erase d,
      ‖∑ v ∈ V, (ρ d p v*F d v)*conj (ρ e p v*F e v)‖) ≤ O)
    (hB : B ≤ ((n:ℝ)+1)^H) (hC : C₀ ≤ ((n:ℝ)+1)^H)
    (hE' : E ≤ 3^n*(((3:ℝ)^u)⁻¹)^2)
    (hO' : O*3^r ≤ 3^(n+x)*((3:ℝ)^u)⁻¹) :
    ‖∑ d ∈ D, ∑ v ∈ V, b v*F d v‖ / 3^n ≤ ((n:ℝ)+1)^exponent k H * decay x u := by
  by_cases hn : n = 0
  · subst n
    have h := s.total
    have hz := zero_degree s h₀ (by simpa using hB) hb hF
    rw [pow_zero,div_one,Nat.cast_zero,zero_add,one_pow,one_mul,show x = 0 by omega]
    refine hz.trans ?_
    simp only [decay,Nat.zero_div,pow_zero,inv_one]
    exact le_add_of_nonneg_right (by positivity)
  have ho₀ : 0 ≤ O := (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => norm_nonneg _).trans hO
  have hρ' (d) (hd : d ∈ D) (p) (hp : p ∈ I) (v) (hv : v ∈ V) :
      ‖ρ d p v‖*(3:ℝ)^r ≤ max C₀ 0 := (hρ d hd p hp v hv).trans (le_max_left _ _)
  exact absorb (by omega) s.total h₀ (le_max_right _ _) ho₀ hB
    (max_le hC (by positivity)) hcard hE' hO' (insert_estimate s h₀ hb hF hρ' hcard hE hO)

private theorem half_power {P : ℝ} {a : ℕ} (hp : 2 ≤ P)
    (h : P^(2*a+2) ≤ (3:ℝ)^x) : P^a ≤ (3:ℝ)^(x/2) := by
  have hp₀ : 0 < P := lt_of_lt_of_le (by norm_num) hp
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 3)).mp
  calc
    _ ≤ (P^a)^2*P^2 := mul_le_mul_of_nonneg_left
      ((by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hp _)) (sq_nonneg _)
    _ = P^(2*a+2) := by rw [← pow_mul,← pow_add,Nat.mul_comm a 2]
    _ ≤ _ := h
    _ ≤ _ := by
      rw [← pow_mul,← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- A single explicit lower threshold works for both the multiplier and
    the distribution parameter. -/
theorem polynomial {T : ℝ} (hn : 1 ≤ n)
    (h : T ≤ ((n:ℝ)+1)^exponent k H * decay x u)
    (hx : ((n:ℝ)+1)^threshold k H J ≤ 3^x)
    (hu : ((n:ℝ)+1)^threshold k H J ≤ 3^u) :
    T ≤ (((n:ℝ)+1)^J)⁻¹ := by
  let P := (n:ℝ)+1
  let a := exponent k H
  have hp : 2 ≤ P := by unfold P; exact_mod_cast (by omega : 2 ≤ n+1)
  have hp₀ : 0 < P := lt_of_lt_of_le (by norm_num) hp
  have half (i : ℕ) (hi : P^threshold k H J ≤ 3^i) :
      ((3:ℝ)^(i/2))⁻¹ ≤ (P^(a+J+1))⁻¹ := by
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (half_power hp hi)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (half x hx) (half u hu))
    (by positivity : 0 ≤ P^a)).trans ?_)
  change P^a*((P^(a+J+1))⁻¹ + (P^(a+J+1))⁻¹) ≤ (P^J)⁻¹
  rw [← two_mul,pow_succ,pow_add]
  field_simp
  exact hp

/-- This includes n=0, where the monic boxes consist only of the constant one. -/
theorem power_bound (s : Setup n x N D V g) (h₀ : 0 ≤ B)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ B*tau v^k)
    (hF : ∀ d ∈ D, ∀ v ∈ V, ‖F d v‖ ≤ B^2*tau d^k*tau (g (d*v))^(k+1))
    (hρ : ∀ d ∈ D, ∀ p ∈ I, ∀ v ∈ V, ‖ρ d p v‖*(3:ℝ)^r ≤ C₀)
    (hcard : I.card ≤ 3^r)
    (hE : (∑ d ∈ D, ∑ v ∈ V, ‖1-∑ p ∈ I, ρ d p v‖^2) ≤ E)
    (hO : (∑ p ∈ I, ∑ d ∈ D, ∑ e ∈ D.erase d,
      ‖∑ v ∈ V, (ρ d p v*F d v)*conj (ρ e p v*F e v)‖) ≤ O)
    (hB : B ≤ ((n:ℝ)+1)^H) (hC : C₀ ≤ ((n:ℝ)+1)^H)
    (hE' : E ≤ 3^n*(((3:ℝ)^u)⁻¹)^2)
    (hO' : O*3^r ≤ 3^(n+x)*((3:ℝ)^u)⁻¹)
    (hx : ((n:ℝ)+1)^threshold k H J ≤ 3^x)
    (hu : ((n:ℝ)+1)^threshold k H J ≤ 3^u) :
    ‖∑ d ∈ D, ∑ v ∈ V, b v*F d v‖ / 3^n ≤ (((n:ℝ)+1)^J)⁻¹ := by
  by_cases hn : n = 0
  · subst n
    simpa using zero_degree s h₀ (by simpa using hB) hb hF
  exact polynomial (by omega) (bound s h₀ hb hF hρ hcard hE hO hB hC hE' hO') hx hu

end Chowla05.Moment
