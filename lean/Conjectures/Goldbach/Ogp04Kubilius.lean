import Conjectures.Goldbach.Ogp04Kubilius.Base

namespace OgpKub
noncomputable section
open Finset OgpKubBase Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

variable (R) [CharZero R] [Module.Free ℤ R] in
theorem reduction : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, exp 1 ≤ X →
    ∀ P : Finset (Ideal R), P ⊆ primes R X →
    ∀ A : Ideal R, A ≠ 0 → ∀ β η : R,
    ∀ μ : Expect (↥P × Bool), Monotone μ →
    (∀ a ∈ block (↥P × Bool) ⌈1000 * log (log X)⌉₊,
      |μ (above a) - ∏ t : P, localH A β η t.val (a (t,false)) (a (t,true))| ≤
        exp (-50*log (log X)) * major (fun p : P => Ideal.absNorm p.val) a) →
    ∀ T : Finset (↥P → ℕ × ℕ),
      |μ (hit (T.image flatV)) - ∑ v ∈ T, ∏ t : P,
        mass A β η t.val (base A t.val β + (v t).1) (base A t.val (β+η) + (v t).2)| ≤
      C / (log X)^10 := by
  obtain ⟨C,hc,hc'⟩ := K_compare R
  refine ⟨C,hc,?_⟩
  intro X hx P hp A ha β η μ hm hd T
  let k := ⌈1000 * log (log X)⌉₊
  let b (v : ↥P → ℕ × ℕ) := univ.sup (fun t => max (v t).1 (v t).2)
  let M := max k (T.sup b) + 1
  let F (t : P) := localH A β η t.val
  have hP (t : P) : Prime t.val := (mem_primes.mp (hp t.property)).1
  have ht : ∀ v ∈ T, ∀ i, (v i).1 < M ∧ (v i).2 < M := by
    intro v hv i
    have hv' : b v ≤ T.sup b := le_sup hv
    have hi : max (v i).1 (v i).2 ≤ b v := le_sup (f := fun t => max (v t).1 (v t).2) (mem_univ i)
    unfold M;omega
  have hr (a : ↥P × Bool → ℕ) (h : a ∈ block (↥P × Bool) k) :
      model F M (above a) = ∏ t, F t (a (t,false)) (a (t,true)) := by
    apply model_above
    intro i
    have hh := in_rect.mp (mem_filter.mp h).1 i
    exact le_trans hh ((le_max_left _ _).trans (Nat.le_succ _))
  have hn := model_mono (h := F) (M := M) fun t => local_pos ha (hP t) β η M
  have hu : ∀ a ∈ block (↥P × Bool) k,
      model F M (above a) ≤ major (fun p : P => Ideal.absNorm p.val) a := by
    intro a h
    rw [hr a h]
    exact prod_le_prod₀ (fun _ _ => H_nonneg ..) (fun t _ => H_tail ha (hP t) β η _ _)
  have hh := hc' X hx P hp μ (model F M) hm hn (T.image flatV) _ (exp_pos _).le le_rfl hu
    (fun a h => by rw [hr a h];exact hd a h)
  rw [model_hit F M T ht] at hh
  simp only [F,local_diff] at hh
  exact hh

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset Filter Real
open scoped Classical

private lemma k_growth {n : ℕ} (hn : 0 < n) :
    ∀ᶠ X : ℝ in atTop, 1 < X ∧ 1 ≤ log (log X) ∧
      100000*(n:ℝ)*log (log X) ≤ log X := by
  have h := (Real.isLittleO_log_id_atTop.def (show 0 < (1:ℝ)/(100000*n) by positivity))
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually h,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with X hx he hv
  change 1 ≤ log (log X) at hv
  refine ⟨hx,hv,?_⟩
  change ‖log (log X)‖ ≤ 1/(100000*(n:ℝ)) * ‖log X‖ at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (log_pos hx),
    abs_of_nonneg (show 0 ≤ log (log X) by linarith),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_comm] at he
  exact he

lemma k_scale {n : ℕ} (hn : 0 < n) :
    ∀ᶠ X : ℝ in atTop,
    let Y := X^(1/(100000*n*log (log X)))
    let k := ⌈1000*log (log X)⌉₊
    2 ≤ Y ∧ Y ≤ X ∧ Y^k ≤ X^(1/4:ℝ) := by
  filter_upwards [k_growth hn] with X hx
  obtain ⟨hx,hv,hl⟩ := hx
  intro Y k
  have h0 : 0 < X := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := le_mul_of_one_le_left (by linarith : 0 ≤ log (log X)) hn'
  have hd : 1 ≤ 100000*(n:ℝ)*log (log X) := by linarith
  have hd' : 0 < 100000*(n:ℝ)*log (log X) := by linarith
  refine ⟨?_,?_,?_⟩
  · refine (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]).trans ?_
    unfold Y
    rw [Real.rpow_def_of_pos h0, exp_le_exp, ← mul_div_assoc, mul_one, le_div_iff₀ hd',one_mul]
    exact hl
  · exact rpow_le_self_of_one_le hx.le (one_div_le_one_div_of_le zero_lt_one hd |>.trans
      (by norm_num))
  · have ht : (k:ℝ) < 1000*log (log X) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    unfold Y
    rw [← Real.rpow_mul_natCast h0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hd']
    linarith

lemma k_decay {n : ℕ} (hn : 0 < n) (D : ℝ) :
    ∀ᶠ X : ℝ in atTop, D * X^(1-1/(2*n:ℝ)) ≤ X * exp (-50*log (log X)) := by
  filter_upwards [k_growth hn,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop D)]
    with X hx hD
  obtain ⟨hx,hv,hl⟩ := hx
  change D ≤ log (log X) at hD
  have h0 : 0 < X := by linarith
  have hD' : D ≤ exp (log (log X)) := hD.trans (by linarith [add_one_le_exp (log (log X))])
  refine le_trans (mul_le_mul_of_nonneg_right hD' (by positivity)) ?_
  rw [Real.rpow_def_of_pos h0,← exp_add]
  have he : 51*log (log X) ≤ log X / (2*n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ log (log X) by linarith)
    linarith
  calc
    _ ≤ exp (log X + -50 * log (log X)) := by
      rw [exp_le_exp,mul_sub, mul_one, ← mul_div_assoc,mul_one]
      linarith only [he]
    _ = _ := by rw [exp_add,exp_log h0]

lemma k_norm {ι R : Type} [Fintype ι] [CommRing R] [IsDedekindDomain R]
    {X Y : ℝ} {k : ℕ} (hx : 0 < X) (hy : 2 ≤ Y) (hyx : Y^k ≤ X^(1/4:ℝ))
    {A : Ideal R} (ha : (Ideal.absNorm A:ℝ) ≤ X^(1/4:ℝ)) {P : ι → Ideal R}
    (hp : ∀ t, (Ideal.absNorm (P t) : ℝ) ≤ Y)
    {a : ι × Bool → ℕ} (ha' : a ∈ block (ι × Bool) k) :
    (Ideal.absNorm (A * ∏ t, P t ^ max (a (t,false)) (a (t,true))) : ℝ) ≤
      X^(1/2:ℝ) := by
  let f := fun t => max (a (t,false)) (a (t,true))
  have hs : ∑ t, f t ≤ k := by
    have h := in_block.mp ha'
    rw [deg,Fintype.sum_prod_type] at h
    refine le_trans (sum_le_sum ?_) h
    intro i _
    rw [Fintype.sum_bool]
    unfold f
    omega
  simp only [map_mul,map_prod,map_pow,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  have ht : (∏ t, (Ideal.absNorm (P t):ℝ) ^ f t) ≤ X^(1/4:ℝ) := by
    calc
      _ ≤ ∏ t, Y ^ f t := prod_le_prod₀ (fun _ _ => by positivity)
        (fun t _ => pow_le_pow_left₀ (by positivity) (hp t) _)
      _ ≤ Y^k := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ (by linarith) hs
      _ ≤ _ := hyx
  refine (mul_le_mul ha ht (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hx]
  norm_num

end
end OgpKub

namespace OgpKub
noncomputable section
open Filter Real

theorem k_dom {n : ℕ} (hn : 0 < n) (D c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, let E := Real.exp (-50*Real.log (Real.log X))
    0 < E ∧ E ≤ 1 ∧ ∀ M : ℝ, c*X ≤ M →
      0 < M ∧ D * X^(1-1/(2*n:ℝ)) ≤ E*M/4 := by
  filter_upwards [k_decay hn (4*D/c),eventually_ge_atTop (exp 1)] with X hd hx
  have hx' := lt_of_lt_of_le (exp_pos 1) hx
  have hl := log_le_log (exp_pos 1) hx
  rw [log_exp] at hl
  intro E
  have hE : 0 < E := exp_pos _
  refine ⟨hE,exp_le_one_iff.mpr (by linarith [log_nonneg hl]),?_⟩
  intro M hM
  refine ⟨lt_of_lt_of_le (mul_pos hc hx') hM,?_⟩
  change _ ≤ X * E at hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hM hE.le]

theorem k_quarter {X : ℝ} (hx : 1 ≤ X) :
    X^(1/4:ℝ) ≤ X^(1/2:ℝ) :=
  rpow_le_rpow_of_exponent_le hx (by norm_num)

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase Real
open scoped Classical

lemma ratio {A D T S U E : ℝ} (ha : 0 < A) (hd : 0 < D) (ht : 0 < T)
    (he : 0 < E) (he1 : E ≤ 1)
    (hs : |A*S-T| ≤ E*T/4) (hu : |D*U-T| ≤ E*T/4) :
    |U/S - A/D| ≤ E * (A/D) := by
  have ht1 : E*T ≤ T := mul_le_of_le_one_left ht.le he1
  have has : T/2 ≤ A*S := by linarith [(abs_le.mp hs).1]
  have hsp : 0 < S := pos_of_mul_pos_right (by linarith : 0 < A*S) ha.le
  have h1 : |D*U-A*S| ≤ E * (A*S) := by
    have hx := mul_le_mul_of_nonneg_left has he.le
    obtain ⟨h2,h3⟩ := abs_le.mp hs
    obtain ⟨h4,h5⟩ := abs_le.mp hu
    rw [abs_le];constructor <;> linarith
  rw [div_sub_div _ _ hsp.ne' hd.ne',abs_div,abs_of_pos (mul_pos hsp hd),
    div_le_iff₀ (mul_pos hsp hd), mul_comm U D, mul_comm S A]
  refine h1.trans_eq ?_
  field_simp

variable {R ι : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R] [Fintype ι]
lemma rate {A : Ideal R} (ha : A ≠ 0) (P : ι → Ideal R) 
    (a : ι × Bool → ℕ) :
    (Ideal.absNorm A : ℝ) / Ideal.absNorm (A * ∏ t, P t ^ max (a (t,false)) (a (t,true))) =
    major (fun t => Ideal.absNorm (P t)) a := by
  have hn : (Ideal.absNorm A:ℝ) ≠ 0 := by exact_mod_cast (gnorm_pos_iff A).mpr ha |>.ne'
  simp only [map_mul,map_prod,map_pow,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,major,
    one_div,inv_pow,prod_inv_distrib]
  rw [← div_div,div_self hn,one_div]

end
end OgpKub

namespace OgpKubBase
noncomputable section
open Finset
open scoped Classical
variable {R : Type} [CommRing R] {n : ℕ} (b : Module.Basis (Fin n) ℤ R)

def coordBox (X : ℕ) : Finset R :=
  (Icc (fun _ : Fin n => -(X:ℤ)) (fun _ => (X:ℤ))).map b.equivFun.symm.toEmbedding

lemma mem_coordBox (X : ℕ) (z : R) :
    z ∈ coordBox b X ↔ ∀ i, |b.repr z i| ≤ (X:ℤ) := by
  rw [coordBox, mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩ i
    change |b.equivFun (b.equivFun.symm w) i| ≤ _
    rw [LinearEquiv.apply_symm_apply, abs_le]
    exact ⟨(mem_Icc.mp hw).1 i, (mem_Icc.mp hw).2 i⟩
  · intro h
    refine ⟨b.equivFun z,mem_Icc.mpr ⟨?_,?_⟩,b.equivFun.symm_apply_apply z⟩
    · exact fun i => (abs_le.mp (h i)).1
    · exact fun i => (abs_le.mp (h i)).2

lemma card_coordBox (X : ℕ) : (coordBox b X).card = (2*X+1)^n := by
  rw [coordBox, card_map, Pi.card_Icc]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

private def fiberBox (X : ℕ) (d : Ideal R) (a : R ⧸ d) :=
  (coordBox b X).filter (fun z => Ideal.Quotient.mk d z = a)

private lemma total_fiber (X : ℕ) (d : Ideal R) [Fintype (R ⧸ d)] :
    ∑ a : R ⧸ d, (fiberBox b X d a).card = (2*X+1)^n := by
  have h := sum_card_fiberwise_eq_card_filter (coordBox b X) univ (Ideal.Quotient.mk d)
  rw [filter_true_of_mem (fun _ _ => mem_univ _),card_coordBox] at h
  exact h

section
variable [IsDedekindDomain R]

/-- A residue can be lifted to a vector of coordinates between 0 and the norm
of the modulus by reducing each integral coordinate separately. -/
private lemma small_lift (d : Ideal R) (hm : 0 < Ideal.absNorm d) (a : R ⧸ d) :
    ∃ r ∈ coordBox b (Ideal.absNorm d), Ideal.Quotient.mk d r = a := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  let m := Ideal.absNorm d
  let q := b.equivFun.symm (fun i => b.repr z i / (m:ℤ))
  refine ⟨z - m • q, (mem_coordBox b _ _).mpr ?_, ?_⟩
  · intro i
    have hq : b.repr q i = b.repr z i / (m:ℤ) :=
      congrFun (b.equivFun.apply_symm_apply _) i
    rw [map_sub, Finsupp.sub_apply, map_nsmul, Finsupp.smul_apply, hq, nsmul_eq_mul]
    have hmi : 0 < (m:ℤ) := by exact_mod_cast hm
    have hdiv := Int.emod_add_mul_ediv (b.repr z i) m
    rw [show b.repr z i - ↑m * (b.repr z i / (m:ℤ)) = b.repr z i % (m:ℤ) by omega,
      abs_of_nonneg (Int.emod_nonneg _ hmi.ne')]
    exact (Int.emod_lt_of_pos _ hmi).le
  · rw [nsmul_eq_mul, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem d),
      zero_mul, sub_zero]

private lemma fiber_inj (X : ℕ) (d : Ideal R) (hm : 0 < Ideal.absNorm d) (a a' : R ⧸ d) :
    (fiberBox b X d a).card ≤ (fiberBox b (X + Ideal.absNorm d) d a').card := by
  obtain ⟨r,hr,he⟩ := small_lift b d hm (a'-a)
  refine card_le_card_of_injOn (fun z => z+r) ?_ (fun _ _ _ _ h => add_right_cancel h)
  intro z hz
  obtain ⟨hz,hza⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨(mem_coordBox b _ _).mpr ?_, ?_⟩
  · intro i
    rw [map_add, Finsupp.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ((mem_coordBox b _ _).mp hz i)
      ((mem_coordBox b _ _).mp hr i))
  · rw [map_add, hza, he, add_sub_cancel]

end

private def boxC (n : ℕ) : ℝ := 2*n*5^(n-1)

private lemma box_growth {X M : ℕ} (_hx : 1 ≤ X) (_hm : M ≤ X) (u v : ℝ)
    (hu : |u| ≤ 5*X) (hv : |v| ≤ 5*X) (hd : |u-v| ≤ 2*M) (n : ℕ) :
    u^n-v^n ≤ boxC n * M * (X:ℝ)^(n-1) := by
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le u v n).trans ?_)
  calc
    _ ≤ (2*(M:ℝ))*n*(5*X)^(n-1) := by
      gcongr
      exact max_le hu hv
    _ = _ := by rw [boxC, mul_pow]; ring

private lemma count_error {n X M F : ℕ} (hx : 1 ≤ X) (hp : 0 < M) (hm : M ≤ X)
    (hupper : M * F ≤ (2*(X+M)+1)^n) (hlower : (2*(X-M)+1)^n ≤ M * F) :
    |(F:ℝ) - (2*(X:ℝ)+1)^n / M| ≤ boxC n * M * (X:ℝ)^(n-1) := by
  have hu := Nat.cast_le (α := ℝ) |>.mpr hupper
  have hl := Nat.cast_le (α := ℝ) |>.mpr hlower
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm] at hl
  push_cast at hu hl
  have hxr : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hmr : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hp)
  have hle : (M:ℝ) ≤ X := by exact_mod_cast hm
  have hmain : |2*(X:ℝ)+1| ≤ 5*X := abs_le.mpr ⟨by linarith,by linarith⟩
  have hub := box_growth hx hm (2*((X:ℝ)+M)+1) _ (by
    rw [abs_le]; constructor <;> linarith) hmain (by rw [abs_le]; constructor <;> linarith) n
  have hlb := box_growth hx hm _ (2*((X:ℝ)-M)+1) hmain (by
    rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) n
  have hm0 : (0:ℝ) < M := by positivity
  have he := le_mul_of_one_le_right
    (show 0 ≤ boxC n * M * (X:ℝ)^(n-1) by unfold boxC; positivity) hmr
  rw [← mul_div_cancel_right₀ (F:ℝ) hm0.ne', ← sub_div, abs_div, abs_of_pos hm0,
    div_le_iff₀ hm0, abs_le]
  constructor <;> linarith only [hu,hl,hub,hlb,he]

section
variable [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R]

private lemma residue_count {X : ℕ} (hx : 1 ≤ X) (d : Ideal R) (hd : d ≠ 0)
    (hm : Ideal.absNorm d ≤ X) (a : R) :
    |(((coordBox b X).filter (fun z => z - a ∈ d)).card:ℝ) -
        (2*(X:ℝ)+1)^n / (Ideal.absNorm d:ℝ)| ≤
      boxC n * (Ideal.absNorm d:ℝ) * (X:ℝ)^(n-1) := by
  let : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
  let : Finite (R ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let _ := Fintype.ofFinite (R ⧸ d)
  let M := Ideal.absNorm d
  let w := Ideal.Quotient.mk d a
  have hp : 0 < M := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd)
  have hcard : Fintype.card (R ⧸ d) = M := by
    rw [← Nat.card_eq_fintype_card, show M = Ideal.absNorm d from rfl,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hupper : M * (fiberBox b X d w).card ≤ (2*(X+M)+1)^n := by
    rw [← total_fiber b (X+M) d]
    simpa only [sum_const, card_univ, hcard, smul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => fiber_inj b X d hp w j))
  have hlower : (2*(X-M)+1)^n ≤ M * (fiberBox b X d w).card := by
    rw [← total_fiber b (X-M) d]
    have hi : X - M + Ideal.absNorm d = X := Nat.sub_add_cancel hm
    simpa only [sum_const, card_univ, hcard, smul_eq_mul, hi] using
      (sum_le_sum (s := univ) (fun j _ => fiber_inj b (X-M) d hp j w))
  have hf : (coordBox b X).filter (fun z => z - a ∈ d) = fiberBox b X d w := by
    ext z
    simp only [fiberBox, w, mem_filter, Ideal.Quotient.eq]
  rw [hf]
  exact count_error hx hp hm hupper hlower

end

private def mulBound :=
  univ.sup (fun i : Fin n × Fin n => ∑ k, (Algebra.leftMulMatrix b (b k) i.1 i.2).natAbs)

private lemma mul_entry {X : ℕ} (hx : 2 ≤ X) (hm : mulBound b ≤ X)
    (z : R) (hz : ∀ k, (b.repr z k).natAbs ≤ 2*X) (i j : Fin n) :
    (Algebra.leftMulMatrix b z i j).natAbs ≤ X^3 := by
  have he : Algebra.leftMulMatrix b z i j =
      ∑ k, b.repr z k * Algebra.leftMulMatrix b (b k) i j := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum, Matrix.sum_apply]
    exact sum_congr rfl fun k _ => by rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, Int.cast_id]
  have hsum : ∑ k, (Algebra.leftMulMatrix b (b k) i j).natAbs ≤ X :=
    (le_sup (f := fun l : Fin n × Fin n =>
      ∑ k, (Algebra.leftMulMatrix b (b k) l.1 l.2).natAbs) (mem_univ (i,j))).trans hm
  rw [he]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, 2*X * (Algebra.leftMulMatrix b (b k) i j).natAbs :=
      sum_le_sum fun k _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ (hz k)
    _ ≤ X*X*X := by rw [← mul_sum]; gcongr
    _ = X^3 := by ring

private lemma det_bound {X : ℕ} (hp : Fintype.card (Equiv.Perm (Fin n)) ≤ X)
    (M : Matrix (Fin n) (Fin n) ℤ) (hm : ∀ i j, (M i j).natAbs ≤ X^3) :
    M.det.natAbs ≤ X^(3*n+1) := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ _i : Fin n, X^3 := by
      refine sum_le_sum fun σ _ => ?_
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul, Int.natAbs_prod]
      exact prod_le_prod (fun i _ => hm (σ i) i)
    _ ≤ X^(3*n+1) := by
      rw [prod_const, card_univ, Fintype.card_fin, sum_const, card_univ, smul_eq_mul,
        ← pow_mul, pow_succ', mul_comm (3:ℕ) n]
      exact Nat.mul_le_mul_right _ hp

section
variable [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R] [Module.Finite ℤ R]

theorem box_main (n : ℕ) (b : Module.Basis (Fin n) ℤ R) (hn : 0 < n) :
    ∃ T : ℕ → Finset R, ∃ c : ℝ, 0 < c ∧ ∃ H N : ℕ, ∀ X : ℕ, N ≤ X →
      BoxSpec (T X) n X c H b := by
  let U := univ.sup (fun i => (b.repr 1 i).natAbs)
  let P := Fintype.card (Equiv.Perm (Fin n))
  refine ⟨coordBox b, boxC n, by unfold boxC; positivity, 3*n+1, 2 + U + P + mulBound b, ?_⟩
  intro X hX
  refine ⟨?_, fun z hz => (mem_coordBox b X z).mpr hz, residue_count b (by omega)⟩
  intro z hz
  have hcoord (i : Fin n) : (b.repr z i).natAbs ≤ X := by
    have := (mem_coordBox b X z).mp (mem_filter.mp hz).1 i
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have hnorm (y : R) (hy : ∀ i, (b.repr y i).natAbs ≤ 2*X) :
      Ideal.absNorm (pr y) ≤ X^(3*n+1) := by
    rw [pr, Ideal.absNorm_span_singleton, Algebra.norm_eq_matrix_det b]
    exact det_bound (show P ≤ X by omega) _ (mul_entry b (by omega) (by omega) y hy)
  refine ⟨hnorm z (fun i => by have := hcoord i; omega), hnorm (z+1) ?_⟩
  intro i
  have hu : (b.repr 1 i).natAbs ≤ U := le_sup (f := fun k => (b.repr 1 k).natAbs) (mem_univ i)
  rw [map_add, Finsupp.add_apply]
  have := hcoord i
  refine (Int.natAbs_add_le _ _).trans ?_
  omega

end
end
end OgpKubBase

namespace OgpKub
noncomputable section
open Finset OgpKubBase
open scoped Classical

variable {R : Type} [CommRing R] {n : ℕ} (b : Module.Basis (Fin n) ℤ R)

private def entryC : ℕ :=
  univ.sup (fun i : Fin n × Fin n × Fin n =>
    (b.repr (b i.1 * b i.2.1) i.2.2).natAbs)

private def mulC : ℕ := n * (n * entryC b) + 1

private lemma linear_bound (x y : R) (i : Fin n) {X Y : ℕ}
    (hx : ∀ j, (b.repr x j).natAbs ≤ X) (hy : ∀ j, (b.repr (y * b j) i).natAbs ≤ Y) :
    (b.repr (y*x) i).natAbs ≤ n * (X*Y) := by
  have he : b.repr (y*x) i = ∑ j, b.repr x j * b.repr (y*b j) i := by
    calc
      _ = b.repr (y * ∑ j, b.repr x j • b j) i := by rw [b.sum_repr]
      _ = _ := by
        rw [mul_sum, map_sum, Finsupp.finsetSum_apply]
        exact sum_congr rfl fun j _ => by
          rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [he]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, X*Y := by
      exact sum_le_sum fun j _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hx j) (hy j)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

private lemma mul_bound (x y : R) {X Y : ℕ}
    (hx : ∀ j, (b.repr x j).natAbs ≤ X) (hy : ∀ j, (b.repr y j).natAbs ≤ Y) (i : Fin n) :
    (b.repr (x*y) i).natAbs ≤ Y * (mulC b * X) := by
  have h (j : Fin n) : (b.repr (x*b j) i).natAbs ≤ n * (X * entryC b) := by
    rw [mul_comm x]
    exact linear_bound b x (b j) i hx (fun k =>
      le_sup (f := fun v : Fin n × Fin n × Fin n =>
        (b.repr (b v.1 * b v.2.1) v.2.2).natAbs) (mem_univ (j,k,i)))
  refine (linear_bound b y x i hy h).trans ?_
  unfold mulC
  calc
    _ = Y * (n * (n * entryC b) * X) := by ring
    _ ≤ _ := by gcongr; omega

section
variable [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R]

lemma small_alpha (hn : 0 < n) (d : Ideal R) (hd : d ≠ 0) :
    ∃ α : R, α ≠ 0 ∧ α ∈ d ∧
      ∀ i, (b.repr α i).natAbs ≤ 2 * ⌊(Ideal.absNorm d:ℝ)^(1/(n:ℝ))⌋₊ := by
  let : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
  let : Finite (R ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let _ := Fintype.ofFinite (R ⧸ d)
  let N := Ideal.absNorm d
  let L := (N:ℝ)^(1/(n:ℝ))
  let m := ⌊L⌋₊
  have hcard : Fintype.card (R ⧸ d) = N := by
    rw [← Nat.card_eq_fintype_card, show N = Ideal.absNorm d from rfl,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hpow : L^n = (N:ℝ) := by
    unfold L
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  have hm : L < 2 * (m:ℝ) + 1 := by
    have hh : L < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hc : (univ : Finset (R ⧸ d)).card < (coordBox b m).card := by
    rw [card_univ,hcard,card_coordBox]
    have hr := pow_lt_pow_left₀ hm (show 0 ≤ L by unfold L; positivity) hn.ne'
    rw [hpow] at hr
    exact_mod_cast hr
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=Ideal.Quotient.mk d) (fun _ _ => mem_univ _)
  refine ⟨x-y,sub_ne_zero.mpr hxy,Ideal.Quotient.eq.mp he,?_⟩
  intro i
  have h : |b.repr (x-y) i| ≤ 2 * (m:ℤ) := by
    rw [map_sub,Finsupp.sub_apply,two_mul]
    exact (abs_sub _ _).trans (add_le_add ((mem_coordBox b m x).mp hx i)
      ((mem_coordBox b m y).mp hy i))
  rw [← Int.natCast_natAbs] at h
  change _ ≤ 2*m
  exact_mod_cast h

omit [CharZero R] in
private lemma approx_multiple (x α : R) (hα : α ≠ 0)
    {X : ℕ} (hα' : ∀ i, (b.repr α i).natAbs ≤ X) :
    ∃ q : R, ∀ i, (b.repr (x-α*q) i).natAbs ≤ mulC b * X := by
  let P : Ideal R := Ideal.span {α}
  let t := Ideal.absNorm P
  have hp : P ≠ 0 := by
    change Ideal.span {α} ≠ ⊥
    exact mt Ideal.span_singleton_eq_bot.mp hα
  have ht : 0 < t := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)
  have hdp : (t:R) * x ∈ P := P.mul_mem_right x (Ideal.absNorm_mem P)
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hdp
  let q := b.equivFun.symm (fun i => b.repr z i / (t:ℤ))
  have hq (i : Fin n) : (b.repr (z-t • q) i).natAbs ≤ t := by
    have hqi : b.repr q i = b.repr z i / (t:ℤ) :=
      congrFun (b.equivFun.apply_symm_apply _) i
    rw [map_sub, Finsupp.sub_apply, map_nsmul, Finsupp.smul_apply, hqi, nsmul_eq_mul]
    have hti : 0 < (t:ℤ) := by exact_mod_cast ht
    have hdiv := Int.emod_add_mul_ediv (b.repr z i) t
    have hlt := Int.emod_lt_of_pos (b.repr z i) hti
    have hnn := Int.emod_nonneg (b.repr z i) hti.ne'
    omega
  have he : α * (z - t • q) = t • (x - α*q) := by
    rw [mul_sub,← hz,nsmul_eq_mul,nsmul_eq_mul]
    ring
  refine ⟨q,?_⟩
  intro i
  have h := mul_bound b α _ hα' hq i
  rw [he,map_nsmul,Finsupp.smul_apply,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
  exact Nat.le_of_mul_le_mul_left h ht

theorem small_repr (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Ideal R, d ≠ 0 → ∀ a : R ⧸ d, ∃ r : R,
      Ideal.Quotient.mk d r = a ∧
      ∀ i, |(b.repr r i : ℝ)| ≤ C * (Ideal.absNorm d : ℝ)^(1/(n:ℝ)) := by
  have hC : 0 < mulC b := Nat.succ_pos _
  refine ⟨(mulC b : ℝ) * 2, by positivity, ?_⟩
  intro d hd a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨α,hα,hαd,hα'⟩ := small_alpha b hn d hd
  obtain ⟨q,hq⟩ := approx_multiple b x α hα hα'
  refine ⟨x-α*q, ?_, ?_⟩
  · rw [map_sub,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hαd,zero_mul,sub_zero]
  intro i
  let L := (Ideal.absNorm d : ℝ)^(1/(n:ℝ))
  have h : |(b.repr (x-α*q) i:ℝ)| ≤ (mulC b:ℝ) * (2 * (⌊L⌋₊:ℝ)) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hq i
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))

end
end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase
open scoped Classical
variable {R : Type} [CommRing R]

private def fiber (d : Ideal R) (T : Finset R) (a : R ⧸ d) :=
  T.filter (fun z => Ideal.Quotient.mk d z = a)

private lemma total (d : Ideal R) [Fintype (R ⧸ d)] (T : Finset R) :
    ∑ a : R ⧸ d, (fiber d T a).card = T.card := by
  have h := sum_card_fiberwise_eq_card_filter T univ (Ideal.Quotient.mk d)
  rw [filter_true_of_mem (fun _ _ => mem_univ _)] at h
  exact h

private lemma translate (d : Ideal R) (J : R → Prop)
    (hl : ∀ a : R ⧸ d, ∃ r : R, Ideal.Quotient.mk d r = a ∧ J r)
    (S T : Finset R) (h : ∀ z ∈ S, ∀ r, J r → z+r ∈ T) (a a' : R ⧸ d) :
    (fiber d S a).card ≤ (fiber d T a').card := by
  obtain ⟨r,he,hr⟩ := hl (a'-a)
  refine card_le_card_of_injOn (fun z => z+r) ?_ (fun _ _ _ _ hz => add_right_cancel hz)
  intro z hz
  obtain ⟨hz,hza⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨h z hz r hr, ?_⟩
  rw [map_add,hza,he,add_sub_cancel]

variable [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R]

theorem count_translations (d : Ideal R) (hd : d ≠ 0) (J : R → Prop)
    (hl : ∀ a : R ⧸ d, ∃ r : R, Ideal.Quotient.mk d r = a ∧ J r)
    (T E : Finset R) (hb : ∀ z ∈ T, ∀ r, J r → z+r ∉ T → z ∈ E ∧ z+r ∈ E) (a : R) :
    |(Ideal.absNorm d : ℝ) * ((T.filter (fun z => z - a ∈ d)).card : ℝ) - T.card| ≤ E.card := by
  let : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
  let : Finite (R ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let _ := Fintype.ofFinite (R ⧸ d)
  let M := Ideal.absNorm d
  let w := Ideal.Quotient.mk d a
  have hcard : Fintype.card (R ⧸ d) = M := by
    rw [← Nat.card_eq_fintype_card, show M = Ideal.absNorm d from rfl,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hupper : M * (fiber d T w).card ≤ (T ∪ E).card := by
    have hu (z : R) (hz : z ∈ T) (r : R) (hr : J r) : z+r ∈ T ∪ E := by
      by_cases ht : z+r ∈ T
      · exact mem_union_left _ ht
      · exact mem_union_right _ (hb z hz r hr ht).2
    rw [← total d (T ∪ E)]
    simpa only [sum_const, card_univ, hcard, smul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => translate d J hl T (T ∪ E) hu w j))
  have hlower : (T \ E).card ≤ M * (fiber d T w).card := by
    have hv (z : R) (hz : z ∈ T \ E) (r : R) (hr : J r) : z+r ∈ T := by
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hz
      exact by_contra (fun h => hn (hb z ht r hr h).1)
    rw [← total d (T \ E)]
    simpa only [sum_const, card_univ, hcard, smul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => translate d J hl (T \ E) T hv j w))
  have hf : T.filter (fun z => z - a ∈ d) = fiber d T w := by
    ext z
    simp only [fiber, w, mem_filter, Ideal.Quotient.eq]
  rw [hf,abs_le]
  have hu : M * (fiber d T w).card ≤ T.card + E.card :=
    hupper.trans (card_union_le _ _)
  have hv : T.card ≤ M * (fiber d T w).card + E.card := by
    have h := card_le_card (show T ⊆ (T \ E) ∪ E by
      intro z hz
      by_cases he : z ∈ E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,he⟩))
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_right hlower _))
  have hur := Nat.cast_le (α := ℝ) |>.mpr hu
  have hvr := Nat.cast_le (α := ℝ) |>.mpr hv
  unfold M at hur hvr
  push_cast at hur hvr
  constructor <;> linarith only [hur,hvr]

theorem count_near {n : ℕ} (b : Module.Basis (Fin n) ℤ R) (H : ℝ)
    (d : Ideal R) (hd : d ≠ 0)
    (hl : ∀ a : R ⧸ d, ∃ r : R, Ideal.Quotient.mk d r = a ∧ ∀ i, |(b.repr r i:ℝ)| ≤ H)
    (T E : Finset R)
    (hb : ∀ z ∈ T, ∀ r, (∀ i, |(b.repr r i:ℝ)| ≤ H) → z+r ∈ T ∪ E ∧ (z ∉ E → z+r ∈ T))
    (β : R) :
    |(Ideal.absNorm d : ℝ) * ((T.filter (fun z => z - β ∈ d)).card : ℝ) - T.card| ≤ E.card := by
  refine count_translations d hd (fun r => ∀ i, |(b.repr r i:ℝ)| ≤ H) hl T E ?_ β
  intro z hz r hr ho
  obtain ⟨hu,he⟩ := hb z hz r hr
  exact ⟨by_contra (fun h => ho (he h)),(mem_union.mp hu).resolve_left ho⟩

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase
open scoped Classical NNReal
variable {R : Type} [CommRing R] {n : ℕ} (b : Module.Basis (Fin n) ℤ R)

private lemma crossing (U : Set (Fin n → ℝ)) (x y c : Fin n → ℝ) {a : ℝ}
    (hx : x ∈ U) (hy : y ∉ U) (hxc : dist x c ≤ a) (hyc : dist y c ≤ a) :
    ∃ z ∈ frontier U, dist c z ≤ a := by
  have hp : IsPreconnected (Metric.closedBall c a) := Metric.isPreconnected_closedBall
  have hs : Metric.closedBall c a ⊆ closure U ∪ closure Uᶜ := by
    intro z _
    by_cases hz : z ∈ U
    · exact Or.inl (subset_closure hz)
    · exact Or.inr (subset_closure (show z ∈ Uᶜ from hz))
  obtain ⟨z,hz,hf⟩ := isPreconnected_closed_iff.mp hp _ _ isClosed_closure isClosed_closure hs
    ⟨x,Metric.mem_closedBall.mpr hxc,subset_closure hx⟩
    ⟨y,Metric.mem_closedBall.mpr hyc,subset_closure (show y ∈ Uᶜ from hy)⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨z,hf,(dist_comm c z).trans_le (Metric.mem_closedBall.mp hz)⟩

private def grid {k m : ℕ} (g : Fin k → Fin (m+1)) : Fin k → ℝ :=
  fun i => ((g i).val:ℝ) / m

private lemma grid_close {k m : ℕ} (hm : 0 < m) (x : Fin k → ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    ∃ g : Fin k → Fin (m+1), dist x (grid g) ≤ 1 / (m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hx0 (i : Fin k) : 0 ≤ x i := hx.1 i
  have hx1 (i : Fin k) : x i ≤ 1 := hx.2 i
  have hle (i : Fin k) : ⌊x i * m⌋₊ ≤ m := by
    calc
      _ ≤ ⌊1 * (m:ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right (hx1 i) hm'.le)
      _ = _ := by simp
  let g : Fin k → Fin (m+1) := fun i => ⟨_,Nat.lt_succ_of_le (hle i)⟩
  refine ⟨g,(dist_pi_le_iff (by positivity)).mpr ?_⟩
  intro i
  rw [Real.dist_eq]
  change |x i - (⌊x i*m⌋₊:ℝ)/m| ≤ _
  have hr := Nat.floor_le (mul_nonneg (hx0 i) hm'.le)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm').mpr hr)),
    sub_le_iff_le_add,← add_div,le_div_iff₀ hm']
  linarith [Nat.lt_floor_add_one (x i*m)]

private def ballBox (y : Fin n → ℝ) (D : ℕ) : Finset R :=
  (coordBox b D).image (fun z => z + b.equivFun.symm (fun i => ⌊y i⌋))

private lemma in_ballBox (t : ℝ) (ht : 0 < t) (R₀ : ℝ) (y : Fin n → ℝ) (z : R)
    (hz : dist (fun i => (b.repr z i:ℝ)/t) y ≤ R₀ / t) :
    z ∈ ballBox b (fun i => y i*t) (⌈R₀⌉₊ + 1) := by
  let o := b.equivFun.symm (fun i => ⌊y i*t⌋)
  refine mem_image.mpr ⟨z-o,(mem_coordBox b _ _).mpr ?_, sub_add_cancel _ _⟩
  intro i
  have ho : b.repr o i = ⌊y i*t⌋ := congrFun (b.equivFun.apply_symm_apply _) i
  have h := (dist_le_pi_dist (fun i => (b.repr z i:ℝ)/t) y i).trans hz
  rw [Real.dist_eq,abs_le] at h
  have h₁ := h.1
  have h₂ := h.2
  rw [le_sub_iff_add_le,add_comm,← sub_eq_add_neg] at h₁
  rw [sub_le_iff_le_add] at h₂
  have l := (le_div_iff₀ ht).mp h₁
  have u := (div_le_iff₀ ht).mp h₂
  rw [sub_mul, div_mul_cancel₀ _ ht.ne'] at l
  rw [add_mul, div_mul_cancel₀ _ ht.ne'] at u
  have hbound : |(b.repr z i:ℝ) - ⌊y i*t⌋| ≤ (⌈R₀⌉₊:ℝ) + 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (y i*t),Int.lt_floor_add_one (y i*t),Nat.le_ceil R₀]
  rw [map_sub,Finsupp.sub_apply,ho]
  exact_mod_cast hbound

private def boundary_cover_ik (s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)))
    (t : ℝ) (m D : ℕ) : Finset R :=
  s.biUnion fun f => (univ : Finset (Fin (n-1) → Fin (m+1))).biUnion fun g =>
    ballBox b (fun i => f (grid g) i*t) D

private lemma cover_card (s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)))
    (t : ℝ) (m D : ℕ) :
    (boundary_cover_ik b s t m D).card ≤ s.card * ((m+1)^(n-1) * (2*D+1)^n) := by
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro f _
  have h : (univ : Finset (Fin (n-1) → Fin (m+1))).card = (m+1)^(n-1) := by simp
  rw [← h]
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro g _
  exact card_image_le.trans_eq (card_coordBox b _)

private lemma in_cover (U : Set (Fin n → ℝ)) (s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)))
    (K : ℝ≥0) (hK : ∀ f ∈ s, LipschitzWith K f)
    (hU : frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1)
    (t H : ℝ) (ht : 0 < t) (hH : 0 < H) (m : ℕ) (hm : 0 < m) (hmt : t / H ≤ m)
    (z : R) (hz : ∃ w ∈ frontier U, dist (fun i => (b.repr z i:ℝ)/t) w ≤ H/t) :
    z ∈ boundary_cover_ik b s t m (⌈((K:ℝ)+1)*H⌉₊ + 1) := by
  obtain ⟨w,hw,hd⟩ := hz
  obtain ⟨f,hfs,hf⟩ := Set.mem_iUnion₂.mp (hU hw)
  obtain ⟨x,hx,rfl⟩ := hf
  obtain ⟨g,hg⟩ := grid_close hm x hx
  have hratio : 1/(m:ℝ) ≤ H/t := by
    rw [div_le_div_iff₀ (by positivity : 0 < (m:ℝ)) ht,one_mul,mul_comm]
    exact (div_le_iff₀ hH).mp hmt
  refine mem_biUnion.mpr ⟨f,hfs,mem_biUnion.mpr ⟨g,mem_univ _,in_ballBox b t ht _ (f (grid g)) z ?_⟩⟩
  exact (dist_triangle _ (f x) _).trans ((add_le_add hd (((hK f hfs).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (hg.trans hratio) (by positivity)))).trans_eq (by ring))

private lemma num_bound (hn : 0 < n) (A K t H : ℝ) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hH : 1 ≤ H) (ht : H ≤ t) :
    A * (((⌈t/H⌉₊:ℝ)+1)^(n-1) * (2*((⌈(K+1)*H⌉₊:ℝ)+1)+1)^n) ≤
      (A+1)*3^(n-1)*(2*K+7)^n * H * t^(n-1) := by
  have hp : 0 < H := by linarith
  have htp : 0 < t := by linarith
  have h1 : 1 ≤ t/H := (one_le_div hp).mpr ht
  have hu : (⌈t/H⌉₊:ℝ)+1 ≤ 3*(t/H) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ t/H by positivity)]
  have hv : 2*((⌈(K+1)*H⌉₊:ℝ)+1)+1 ≤ (2*K+7)*H := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (K+1)*H by positivity)]
  calc
    _ ≤ (A+1) * ((3*(t/H))^(n-1) * ((2*K+7)*H)^n) := by gcongr; linarith
    _ = _ := by
      rw [mul_pow,mul_pow,div_pow,show H^n = H^(n-1)*H by
        rw [← pow_succ,Nat.sub_add_cancel hn]]
      field_simp

theorem boundary (hn : 0 < n) (U : Set (Fin n → ℝ))
    (hb : ∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t H : ℝ, 1 ≤ H → H ≤ t → ∀ T : Finset R,
      (∀ z : R, z ∈ T ↔ (fun i => (b.repr z i : ℝ) / t) ∈ U) →
      ∃ E : Finset R, (E.card:ℝ) ≤ C * H * t^(n-1) ∧
        ∀ z ∈ T, ∀ r, (∀ i, |(b.repr r i : ℝ)| ≤ H) →
          z+r ∈ T ∪ E ∧ (z ∉ E → z+r ∈ T) := by
  obtain ⟨s,hs,hU⟩ := hb
  choose! k hk using hs
  let K : ℝ≥0 := s.sup k
  have hK : ∀ f ∈ s, LipschitzWith K f :=
    fun f hf => (hk f hf).weaken (le_sup (f := k) hf)
  refine ⟨((s.card:ℝ)+1) * 3^(n-1) * (2*(K:ℝ)+7)^n, by positivity, ?_⟩
  intro t H hH ht T hT
  have hHp : 0 < H := by linarith
  have htp : 0 < t := by linarith
  let m := ⌈t/H⌉₊
  let D := ⌈((K:ℝ)+1)*H⌉₊ + 1
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  refine ⟨boundary_cover_ik b s t m D,?_,?_⟩
  · refine le_trans ?_ (num_bound hn s.card K t H (by positivity) (by positivity) hH ht)
    exact_mod_cast cover_card b s t m D
  intro z hz r hr
  by_cases hh : z+r ∈ T
  · exact ⟨mem_union_left _ hh, fun _ => hh⟩
  let x := fun i => (b.repr z i:ℝ)/t
  let y := fun i => (b.repr (z+r) i:ℝ)/t
  have hx : x ∈ U := (hT z).mp hz
  have hy : y ∉ U := mt (hT (z+r)).mpr hh
  have hd : dist y x ≤ H/t := by
    refine (dist_pi_le_iff (by positivity)).mpr ?_
    intro i
    change dist ((b.repr (z+r) i:ℝ)/t) ((b.repr z i:ℝ)/t) ≤ _
    rw [Real.dist_eq,map_add,Finsupp.add_apply,Int.cast_add,← sub_div,add_sub_cancel_left,
      abs_div,abs_of_pos htp]
    exact div_le_div_of_nonneg_right (hr i) htp.le
  have hx' := crossing U x y x hx hy (by rw [dist_self]; positivity) hd
  have hy' := crossing U x y y hx hy ((dist_comm _ _).trans_le hd)
    (by rw [dist_self]; positivity)
  have hxE := in_cover b U s K hK hU t H htp hHp m hm (Nat.le_ceil _) z hx'
  have hyE := in_cover b U s K hK hU t H htp hHp m hm (Nat.le_ceil _) (z+r) hy'
  exact ⟨mem_union_right _ hyE,fun h => (h hxE).elim⟩

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase Filter
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ R)

private lemma scale_eq (hn : 0 < n) {X : ℝ} (hx : 0 < X) :
    X^(1/(2*n:ℝ)) * (X^(1/(n:ℝ)))^(n-1) = X^(1-1/(2*n:ℝ)) := by
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, Nat.cast_sub hn, Nat.cast_one]
  have hn' : (0:ℝ) < n := by positivity
  congr 1
  field_simp
  ring

theorem k_residue (hn : 0 < n) (U : Set (Fin n → ℝ))
    (hb : ∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ T : Finset R,
      (∀ z : R, z ∈ T ↔ (fun i => (b.repr z i : ℝ) / X^(1/(n:ℝ))) ∈ U) →
      ∀ d : Ideal R, d ≠ 0 → (Ideal.absNorm d:ℝ) ≤ X^(1/2:ℝ) → ∀ β : R,
        |(Ideal.absNorm d : ℝ) * ((T.filter (fun z => z - β ∈ d)).card : ℝ) - T.card| ≤
          C * X^(1-1/(2*n:ℝ)) := by
  obtain ⟨A,hA,ha⟩ := small_repr b hn
  obtain ⟨B,hB,hb'⟩ := boundary b hn U hb
  refine ⟨B*(A+1),by positivity,?_⟩
  have htop := tendsto_rpow_atTop (show 0 < 1/(2*n:ℝ) by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),htop.eventually (eventually_ge_atTop (A+1))]
    with X hx hX
  intro T hT
  let Y := X^(1/(2*n:ℝ))
  let t := X^(1/(n:ℝ))
  change A+1 ≤ Y at hX
  have hY : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hH : 1 ≤ (A+1)*Y := one_le_mul_of_one_le_of_one_le (by linarith) hY
  have ht : (A+1)*Y ≤ t := by
    have hh : Y*Y = t := by
      unfold Y t
      rw [← Real.rpow_add hx]
      congr 1
      ring
    exact (mul_le_mul_of_nonneg_right hX hYp.le).trans_eq hh
  obtain ⟨E,hE,he⟩ := hb' t _ hH ht T hT
  intro d hd hm β
  have hd' : (Ideal.absNorm d:ℝ)^(1/(n:ℝ)) ≤ Y := by
    refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq ?_
    rw [← Real.rpow_mul hx.le]
    unfold Y
    congr 1
    ring
  have hl (a : R ⧸ d) :
      ∃ r : R, Ideal.Quotient.mk d r = a ∧ ∀ i, |(b.repr r i:ℝ)| ≤ (A+1)*Y := by
    obtain ⟨r,hr,hr'⟩ := ha d hd a
    refine ⟨r,hr,fun i => (hr' i).trans ?_⟩
    gcongr
    linarith
  refine ((count_near b _ d hd hl T E he β).trans hE).trans_eq ?_
  rw [← scale_eq hn hx]
  unfold t Y
  ring

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase Filter
open scoped Classical
variable {R : Type} [CommRing R] {n : ℕ} (b : Module.Basis (Fin n) ℤ R)

private lemma translate_bound {t s x : ℝ} {k : ℕ} (ht : 0 < t) (hst : 1 ≤ s*t)
    (hk : (k:ℝ) ≤ s*t) (z : ℤ) (hz : |z| ≤ (k:ℤ)) :
    dist (((⌊x*t⌋ : ℤ) + z : ℤ) / t : ℝ) x < 4*s := by
  have hz' : |(z:ℝ)| ≤ k := by exact_mod_cast hz
  have hz'' := abs_le.mp (hz'.trans hk)
  have hfl := Int.floor_le (x*t)
  have hfu := Int.lt_floor_add_one (x*t)
  rw [Real.dist_eq, abs_lt]
  push_cast
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht]
    linarith

theorem k_size (hn : 0 < n) (U : Set (Fin n → ℝ)) (hU : Bornology.IsBounded U)
    (hb : ∃ x : Fin n → ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ T : Finset R,
      (∀ z : R, z ∈ T ↔ (fun i => (b.repr z i : ℝ) / X^(1/(n:ℝ))) ∈ U) ∧
      c * X ≤ (T.card:ℝ) := by
  obtain ⟨x,r,hr,hu⟩ := hb
  let s := r/4
  have hs : 0<s := by unfold s; positivity
  have hball : Metric.ball x (4*s) ⊆ U := by
    rw [show 4*s=r by unfold s; ring]
    exact hu
  obtain ⟨m,hm⟩ := (Metric.isBounded_iff_subset_closedBall (0:Fin n→ℝ)).mp hU
  let M := max 1 m
  have hM : 1≤M := le_max_left _ _
  have hu' : U ⊆ Metric.closedBall 0 M :=
    hm.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  refine ⟨s^n,by positivity,?_⟩
  have htop := tendsto_rpow_atTop (show 0 < 1/(n:ℝ) by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ), (htop.const_mul_atTop hs).eventually
    (eventually_ge_atTop 1)] with X hx hst
  let t := X^(1/(n:ℝ))
  have ht : 0 < t := by unfold t; positivity
  change 1 ≤ s*t at hst
  let Y := ⌈M*t⌉₊
  let T := (coordBox b Y).filter (fun z => (fun i => (b.repr z i : ℝ) / t) ∈ U)
  have hT (z : R) : z ∈ T ↔ (fun i => (b.repr z i : ℝ) / t) ∈ U := by
    refine ⟨fun hz => (mem_filter.mp hz).2, fun hz => mem_filter.mpr ⟨?_,hz⟩⟩
    have h := Metric.mem_closedBall.mp (hu' hz)
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)] at h
    refine (mem_coordBox b _ _).mpr ?_
    intro i
    have h' := h i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht] at h'
    have hy : M*t ≤ (Y:ℝ) := Nat.le_ceil _
    exact_mod_cast h'.trans hy
  refine ⟨T,hT,?_⟩
  let k := ⌊s*t⌋₊
  let o := b.equivFun.symm (fun i => ⌊x i*t⌋)
  have hcard : (2*k+1)^n ≤ T.card := by
    rw [← card_coordBox b]
    refine card_le_card_of_injOn (fun z => o + z) ?_ (fun _ _ _ _ h => add_left_cancel h)
    intro w hw
    refine (hT _).mpr (hball ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
    intro i
    have ho : b.repr o i = ⌊x i*t⌋ := congrFun (b.equivFun.apply_symm_apply _) i
    simp only [map_add, Finsupp.add_apply, ho]
    exact translate_bound (x := x i) ht hst (Nat.floor_le (by linarith))
      _ ((mem_coordBox b k w).mp hw i)
  have hp : t^n = X := by
    unfold t
    rw [one_div,Real.rpow_inv_natCast_pow hx.le hn.ne']
  have hl : s*t ≤ 2*k+1 := by
    have hl' : s*t < (k:ℝ)+1 := Nat.lt_floor_add_one (s*t)
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ = (s*t)^n := by rw [mul_pow,hp]
    _ ≤ (2*(k:ℝ)+1)^n := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ _ := by exact_mod_cast hcard

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase Filter
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ R)

theorem k_erased (hn : 0 < n) (U : Set (Fin n → ℝ))
    (hb : ∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ T : Finset R,
      (∀ z : R, z ∈ T ↔ (fun i => (b.repr z i : ℝ) / X^(1/(n:ℝ))) ∈ U) →
      ∀ d : Ideal R, d ≠ 0 → (Ideal.absNorm d:ℝ) ≤ X^(1/2:ℝ) → ∀ β η : R,
        |(Ideal.absNorm d : ℝ) * ((T.filter (fun z => z - β ∈ d ∧ z ≠ 0 ∧ z+η ≠ 0)).card : ℝ) -
          T.card| ≤ C * X^(1-1/(2*n:ℝ)) := by
  obtain ⟨C,hC,h⟩ := k_residue b hn U hb
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hX hx
  intro T hT d hd hm β η
  let F := T.filter (fun z => z - β ∈ d)
  let E := T.filter (fun z => z - β ∈ d ∧ z ≠ 0 ∧ z+η ≠ 0)
  have h₁ : E ⊆ F := by
    intro z hz
    obtain ⟨hz,hz',_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'⟩
  have h₂ : F ⊆ insert 0 (insert (-η) E) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    by_cases h0 : z = 0
    · rw [h0]
      exact mem_insert_self _ _
    refine mem_insert_of_mem ?_
    by_cases h1 : z+η = 0
    · rw [eq_neg_of_add_eq_zero_left h1]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_filter.mpr ⟨hz,hz',h0,h1⟩)
  have hle : (E.card:ℝ) ≤ F.card := by exact_mod_cast card_le_card h₁
  have hge : (F.card:ℝ) ≤ E.card + 2 := by
    have hh : F.card ≤ E.card + 2 := (card_le_card h₂).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
    exact_mod_cast hh
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (Ideal.absNorm d:ℝ) ≤ X^(1-1/(2*n:ℝ)) := by
    refine hm.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
    have hdiv : (1:ℝ)/(2*n) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hu := abs_le.mp (hX T hT d hd hm β)
  have hpos : 0 ≤ (Ideal.absNorm d:ℝ) := by positivity
  change |(Ideal.absNorm d:ℝ) * (E.card:ℝ) - T.card| ≤ _
  have hmul₁ := mul_le_mul_of_nonneg_left hle hpos
  have hmul₂ := mul_le_mul_of_nonneg_left hge hpos
  unfold F at hmul₁ hmul₂
  rw [abs_le]
  constructor <;> linarith only [hu,hq,hmul₁,hmul₂]

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset UniqueFactorizationMonoid OgpKubBase
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
variable {A p : Ideal R} {β η : R} {i j : ℕ}

lemma H_flat_left (ha : A ≠ 0) (hp : Prime p) (hi : i < base A p β) (j : ℕ) (η : R) :
    H A β η p i j = H A β η p (i+1) j := by
  refine le_antisymm ?_ (H_anti ha hp (Nat.le_succ _) le_rfl)
  by_cases he : Event A β η p i j
  · have hf : Event A β η p (i+1) j := by
      obtain ⟨u,hu,_,hj⟩ := he
      exact ⟨u,hu,Ideal.pow_le_pow_right (hi.trans_le (base_mono ha hp hu)) (mem_base ..),hj⟩
    have hl := base_le A p β
    rw [H_value ha hp he, H_value ha hp hf,
        show max i j-val A p = max (i+1) j-val A p by omega]
  · rw [H_zero he]
    exact H_nonneg ..

lemma H_flat_right (ha : A ≠ 0) (hp : Prime p) (hj : j < base A p (β+η)) (i : ℕ) :
    H A β η p i j = H A β η p i (j+1) := by
  refine le_antisymm ?_ (H_anti ha hp le_rfl (Nat.le_succ _))
  by_cases he : Event A β η p i j
  · have hf : Event A β η p i (j+1) := by
      obtain ⟨u,hu,hi,_⟩ := he
      have hu' : u+η-(β+η) ∈ A := by simpa using hu
      exact ⟨u,hu,hi,Ideal.pow_le_pow_right (hj.trans_le (base_mono ha hp hu')) (mem_base ..)⟩
    have hl := base_le A p (β+η)
    rw [H_value ha hp he, H_value ha hp hf,
        show max i j-val A p = max i (j+1)-val A p by omega]
  · rw [H_zero he]
    exact H_nonneg ..

lemma mass_support (ha : A ≠ 0) (hp : Prime p)
    (hm : mass A β η p i j ≠ 0) :
    base A p β ≤ i ∧ base A p (β+η) ≤ j ∧ Event A β η p i j := by
  have hh := lt_of_le_of_ne (mass_nonneg ha hp β η i j) (Ne.symm hm)
  refine ⟨le_of_not_gt ?_,le_of_not_gt ?_,H_event (hh.trans_le (mass_le ha hp β η i j))⟩
  · intro hl
    apply hm
    unfold mass
    rw [H_flat_left ha hp hl j η, H_flat_left ha hp hl (j+1) η]
    ring
  · intro hl
    apply hm
    unfold mass
    rw [H_flat_right ha hp hl i, H_flat_right ha hp hl (i+1)]
    ring

lemma rectangle (ha : A ≠ 0) (hp : Prime p) (β η : R) (i j r s : ℕ) :
    let a := base A p β+i
    let b := base A p (β+η)+j
    let tot := ∑ u ∈ range r, ∑ v ∈ range s, mass A β η p (a+u) (b+v)
    H A β η p a b -
      ((1/(Ideal.absNorm p:ℝ))^r + (1/(Ideal.absNorm p:ℝ))^s) ≤ tot ∧
      tot ≤ H A β η p a b := by
  intro a b tot
  have he : tot = _ := telescope A β η p a b r s
  have h1 : H A β η p (a+r) (b+s) ≤ H A β η p a (b+s) :=
    H_anti ha hp (Nat.le_add_right _ _) le_rfl
  obtain ⟨hq,hq'⟩ := r_bounds hp
  have h2 : H A β η p (a+r) b ≤ (1/(Ideal.absNorm p:ℝ))^r := by
    rw [show a+r = base A p β + (i+r) by unfold a; omega]
    exact (H_tail ha hp β η (i+r) j).trans (pow_le_pow_of_le_one hq.le (by linarith) (by omega))
  have h3 : H A β η p a (b+s) ≤ (1/(Ideal.absNorm p:ℝ))^s := by
    rw [show b+s = base A p (β+η) + (j+s) by unfold b; omega]
    exact (H_tail ha hp β η i (j+s)).trans (pow_le_pow_of_le_one hq.le (by linarith) (by omega))
  constructor
  · linarith only [he,h2,h3,H_nonneg A β η p (a+r) (b+s)]
  · linarith only [he,h1,H_nonneg A β η p (a+r) b]

lemma mass_sum_range (ha : A ≠ 0) (hp : Prime p) (β η : R) (M : ℕ) :
    let a := base A p β
    let b := base A p (β+η)
    let tot := ∑ i ∈ range M, ∑ j ∈ range M, mass A β η p (a+i) (b+j)
    1 - 2*(1/(Ideal.absNorm p:ℝ))^M ≤ tot ∧ tot ≤ 1 := by
  simpa only [Nat.add_zero,H_base ha hp β η,two_mul] using
    rectangle ha hp β η 0 0 M M

end
end OgpKub

namespace OgpKub
noncomputable section
open Finset OgpKubBase
open scoped Classical
variable {ι R : Type} [CommRing R] [IsDedekindDomain R]
variable {A p : Ideal R} {β η : R} {P : ι → Ideal R} {S : Finset R}

def actual (A : Ideal R) (β η : R) (P : ι → Ideal R) (z : R) : ι → ℕ × ℕ :=
  fun t => (val (pr z) (P t) - base A (P t) β,
    val (pr (z+η)) (P t) - base A (P t) (β+η))

def emp (A : Ideal R) (β η : R) (P : ι → Ideal R) (S : Finset R) : Expect (ι × Bool) where
  toFun f := (∑ z ∈ S, f (flatV (actual A β η P z))) / S.card
  map_add' f g := by simp [sum_add_distrib,add_div]
  map_smul' c f := by simp [← mul_sum,mul_div_assoc]

lemma emp_mono (A : Ideal R) (β η : R) (P : ι → Ideal R) (S : Finset R) :
    Monotone (emp A β η P S) := by
  intro f g hle
  exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => hle _) (Nat.cast_nonneg _)

lemma val_pr_iff (hp : Prime p) {u : R} (hu : u ≠ 0) (k : ℕ) :
    k ≤ val (pr u) p ↔ u ∈ p^k := by
  have h0 : pr u ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hu
  rw [val_iff h0 hp, pr, Ideal.span_singleton_le_iff_mem]

lemma base_val (ha : A ≠ 0) (hp : Prime p) {u z : R} (huz : u-z ∈ A) (hu : u ≠ 0) :
    base A p z ≤ val (pr u) p :=
  (val_pr_iff hp hu _).mpr (Ideal.pow_le_pow_right (base_mono ha hp huz) (mem_base ..))

lemma offset_iff (ha : A ≠ 0) (hp : Prime p) {u z : R} (huz : u-z ∈ A) (hu : u ≠ 0) (k : ℕ) :
    k ≤ val (pr u) p - base A p z ↔ u ∈ p^(base A p z + k) := by
  have hl := base_val ha hp huz hu
  rw [← val_pr_iff hp hu]
  omega

lemma actual_iff (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) {z : R}
    (hz : z-β ∈ A) (hz0 : z ≠ 0) (hz1 : z+η ≠ 0) (a : ι × Bool → ℕ) :
    a ≤ flatV (actual A β η P z) ↔
    Joint A β η P (shifted A P β (fun t => a (t,false)))
      (shifted A P (β+η) (fun t => a (t,true))) z := by
  have hη : z+η-(β+η) ∈ A := by simpa using hz
  rw [flat_le, Joint, and_iff_right hz]
  exact forall_congr' fun t => and_congr (offset_iff ha (hp t) hz hz0 _)
    (offset_iff ha (hp t) hη hz1 _)

omit [CommRing R] [IsDedekindDomain R] in
private lemma filter_eq (T : Finset R) (f : R → Prop) [DecidablePred f] :
    ((T.filter f).card : ℝ) = ∑ z ∈ T, if f z then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem emp_above [Fintype ι] (ha : A ≠ 0) (hp : ∀ t, Prime (P t))
    (hs : ∀ z ∈ S, z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0) (a : ι × Bool → ℕ) :
    emp A β η P S (above a) =
    ((S.filter (Joint A β η P (shifted A P β (fun t => a (t,false)))
      (shifted A P (β+η) (fun t => a (t,true))))).card : ℝ) / S.card := by
  change (∑ z ∈ S, above a (flatV (actual A β η P z))) / S.card = _
  congr 1
  rw [filter_eq]
  apply sum_congr rfl
  intro z hz
  simp only [above, actual_iff ha hp (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2]

def raiseV (A : Ideal R) (β η : R) (P : ι → Ideal R) (v : ι → ℕ × ℕ) : ι → ℕ × ℕ :=
  fun i => (base A (P i) β + (v i).1, base A (P i) (β+η) + (v i).2)

lemma raiseV_inj (A : Ideal R) (β η : R) (P : ι → Ideal R) :
    Function.Injective (raiseV A β η P) := by
  intro v w h
  funext i
  have he := congrFun h i
  simp only [raiseV, Prod.mk.injEq, Nat.add_right_inj] at he
  exact Prod.ext he.1 he.2

def reduced (A : Ideal R) (β η : R) (P : ι → Ideal R) (T : Finset (ι → ℕ × ℕ)) :=
  T.preimage (raiseV A β η P) (raiseV_inj A β η P).injOn

lemma val_exact (hp : Prime p) {u : R} (hu : u ≠ 0) (k : ℕ) :
    (u ∈ p^k ∧ u ∉ p^(k+1)) ↔ val (pr u) p = k := by
  rw [← val_pr_iff hp hu, ← val_pr_iff hp hu]
  omega

def exactV (P : ι → Ideal R) (η : R) (T : Finset (ι → ℕ × ℕ)) (z : R) : Prop :=
  ∃ t ∈ T, ∀ i, (z ∈ P i^(t i).1 ∧ z ∉ P i^((t i).1+1)) ∧
    (z+η ∈ P i^(t i).2 ∧ z+η ∉ P i^((t i).2+1))

lemma actual_hit [Fintype ι] (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) {z : R}
    (hz : z-β ∈ A) (hz0 : z ≠ 0) (hz1 : z+η ≠ 0) (T : Finset (ι → ℕ × ℕ)) :
    flatV (actual A β η P z) ∈ (reduced A β η P T).image flatV ↔ exactV P η T z := by
  have hη : z+η-(β+η) ∈ A := by simpa using hz
  have h1 (i : ι) := Nat.add_sub_of_le (base_val ha (hp i) hz hz0)
  have h2 (i : ι) := Nat.add_sub_of_le (base_val ha (hp i) hη hz1)
  simp only [mem_image,flat_inj.eq_iff,exists_eq_right,reduced,mem_preimage]
  constructor
  · intro ht
    refine ⟨_,ht,fun i => ?_⟩
    rw [val_exact (hp i) hz0, val_exact (hp i) hz1]
    exact ⟨(h1 i).symm,(h2 i).symm⟩
  · rintro ⟨t,ht,h⟩
    have he : raiseV A β η P (actual A β η P z) = t := by
      funext i
      exact Prod.ext ((h1 i).trans ((val_exact (hp i) hz0 _).mp (h i).1))
        ((h2 i).trans ((val_exact (hp i) hz1 _).mp (h i).2))
    rwa [he]

theorem emp_hit [Fintype ι] (ha : A ≠ 0) (hp : ∀ t, Prime (P t))
    (hs : ∀ z ∈ S, z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0) (T : Finset (ι → ℕ × ℕ)) :
    emp A β η P S (hit ((reduced A β η P T).image flatV)) =
      ((S.filter (exactV P η T)).card : ℝ) / S.card := by
  change (∑ z ∈ S, hit _ (flatV (actual A β η P z))) / S.card = _
  congr 1
  rw [filter_eq]
  apply sum_congr rfl
  intro z hz
  simp only [hit, actual_hit ha hp (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2]

theorem reduced_sum [Fintype ι] [Module.Finite ℤ R] (ha : A ≠ 0) (hp : ∀ t, Prime (P t))
    (β η : R) (T : Finset (ι → ℕ × ℕ)) :
    (∑ v ∈ reduced A β η P T, ∏ i, mass A β η (P i)
      (base A (P i) β + (v i).1) (base A (P i) (β+η) + (v i).2)) =
    ∑ t ∈ T, ∏ᶠ i, mass A β η (P i) (t i).1 (t i).2 := by
  simp only [finprod_eq_prod_of_fintype]
  refine Finset.sum_preimage (raiseV A β η P) T (raiseV_inj A β η P).injOn
    (fun t => ∏ i, mass A β η (P i) (t i).1 (t i).2) ?_
  intro t _ ht
  by_contra h
  have hh (i : ι) : mass A β η (P i) (t i).1 (t i).2 ≠ 0 :=
    fun he => h (prod_eq_zero (mem_univ i) he)
  apply ht
  refine ⟨fun i => ((t i).1 - base A (P i) β, (t i).2 - base A (P i) (β+η)), ?_⟩
  funext i
  obtain ⟨h1,h2,_⟩ := mass_support ha (hp i) (hh i)
  exact Prod.ext (Nat.add_sub_of_le h1) (Nat.add_sub_of_le h2)

theorem empirical [Module.Finite ℤ R] {D : Finset (Ideal R)}
    (ha : A ≠ 0) (hp : ∀ t : D, Prime t.val)
    (hs : ∀ z ∈ S, z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0)
    {W : Set R} {I : Set (Ideal R)} (hw : W = ↑S) (hi : I = ↑D) {E : ℝ}
    (hd : ∀ T : Finset (↥D → ℕ × ℕ),
      |emp A β η (fun t : D => t.val) S (hit (T.image flatV)) -
        ∑ v ∈ T, ∏ t : D, mass A β η t.val
          (base A t.val β + (v t).1) (base A t.val (β+η) + (v t).2)| ≤ E) :
    ∀ T : Finset (↥I → ℕ × ℕ),
      |((Set.ncard {z ∈ W | exactV (fun t : I => t.val) η T z} : ℝ)/W.ncard) -
        (∑ t ∈ T, ∏ᶠ p : ↥I, mass A β η p.val (t p).1 (t p).2)| ≤ E := by
  subst I W
  intro T
  have ht := hd (reduced A β η (fun t : D => t.val) T)
  rw [emp_hit ha hp hs, reduced_sum ha hp] at ht
  have he : {z ∈ (↑S : Set R) | exactV (fun t : (↑D : Set (Ideal R)) => t.val) η T z} =
      ↑(S.filter (exactV (fun t : D => t.val) η T)) := by
    ext z
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter]
    exact Iff.rfl
  rw [he,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact ht

end
end OgpKub

namespace OgpKubBase
private lemma cube_cover_Icc (d m : ℕ) (hm : 0 < m) :
    Set.Icc (0 : Fin d → ℝ) 1 ⊆
      ⋃ α : Fin d → Fin m,
        Metric.closedBall (fun i : Fin d => (2 * ((α i : ℕ) : ℝ) + 1) / (2 * (m : ℝ)))
          (1 / (2 * (m : ℝ))) := by
  intro x hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hR_nonneg : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
  let α : Fin d → Fin m := fun i =>
    ⟨min (m - 1) ⌊(m : ℝ) * x i⌋₊, by omega⟩
  refine Set.mem_iUnion.mpr ⟨α, ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hR_nonneg]
  intro i
  have hxi0 : 0 ≤ x i := hx.1 i
  have hxi1 : x i ≤ 1 := hx.2 i
  rw [Real.dist_eq, abs_le]
  have hlo : ((α i : ℕ) : ℝ) / (m : ℝ) ≤ x i := by
    rw [div_le_iff₀ hm_pos]
    have h1 : (α i : ℕ) ≤ ⌊(m : ℝ) * x i⌋₊ := Nat.min_le_right _ _
    have h2 : ((α i : ℕ) : ℝ) ≤ (⌊(m : ℝ) * x i⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊(m : ℝ) * x i⌋₊ : ℝ) ≤ (m : ℝ) * x i := Nat.floor_le (by positivity)
    linarith
  have hhi : x i ≤ (((α i : ℕ) : ℝ) + 1) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    by_cases hcase : ⌊(m : ℝ) * x i⌋₊ ≤ m - 1
    · have hmin : (α i : ℕ) = ⌊(m : ℝ) * x i⌋₊ := Nat.min_eq_right hcase
      rw [hmin]
      have hlt := Nat.lt_floor_add_one ((m : ℝ) * x i)
      linarith
    · have hmin : (α i : ℕ) = m - 1 := Nat.min_eq_left (by omega)
      rw [hmin]
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : (m - 1 : ℕ) + 1 = m := by omega
        exact_mod_cast this
      rw [hcast]
      nlinarith
  have hsub1 : (2 * ((α i : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ)) =
      ((α i : ℕ) : ℝ) / (m : ℝ) := by
    field_simp
    ring
  have hsub2 : (2 * ((α i : ℕ) : ℝ) + 1) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) =
      (((α i : ℕ) : ℝ) + 1) / (m : ℝ) := by
    field_simp
    ring
  constructor <;> linarith

private lemma volume_closedBall_pi (n : ℕ) (y : Fin n → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    MeasureTheory.volume (Metric.closedBall y R) = (ENNReal.ofReal (2 * R)) ^ n := by
  have hEq : Metric.closedBall y R =
      Set.univ.pi (fun i : Fin n => Set.Icc (y i - R) (y i + R)) := by
    ext z
    simp only [Metric.mem_closedBall, dist_pi_le_iff hR, Real.dist_eq, abs_le,
      Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith
  rw [hEq, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc]
  have hdiff : ∀ i : Fin n, (y i + R) - (y i - R) = 2 * R := fun i => by ring
  simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma volume_lipschitz_image_Icc_eq_zero (n : ℕ) (hn : 0 < n)
    (f : (Fin (n - 1) → ℝ) → (Fin n → ℝ)) (k : NNReal) (hf : LipschitzWith k f) :
    MeasureTheory.volume (f '' Set.Icc 0 1) = 0 := by
  refine le_antisymm ?_ bot_le
  have hbound : ∀ m : ℕ, 1 ≤ m →
      MeasureTheory.volume (f '' Set.Icc 0 1) ≤
        ENNReal.ofReal ((k : ℝ) ^ n / (m : ℝ)) := by
    intro m hm
    have hm_pos : 0 < m := by omega
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    let c : (Fin (n - 1) → Fin m) → (Fin (n - 1) → ℝ) :=
      fun α i => (2 * ((α i : ℕ) : ℝ) + 1) / (2 * (m : ℝ))
    have hcov : f '' Set.Icc 0 1 ⊆
        ⋃ α : Fin (n - 1) → Fin m,
          Metric.closedBall (f (c α)) ((k : ℝ) / (2 * (m : ℝ))) := by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hx' := cube_cover_Icc (n - 1) m hm_pos hx
      rcases Set.mem_iUnion.mp hx' with ⟨α, hα⟩
      refine Set.mem_iUnion.mpr ⟨α, ?_⟩
      rw [Metric.mem_closedBall] at hα ⊢
      calc dist (f x) (f (c α))
          ≤ (k : ℝ) * dist x (c α) := hf.dist_le_mul x (c α)
        _ ≤ (k : ℝ) * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hα k.coe_nonneg
        _ = (k : ℝ) / (2 * (m : ℝ)) := by ring
    have hR : 0 ≤ (k : ℝ) / (2 * (m : ℝ)) := by positivity
    calc MeasureTheory.volume (f '' Set.Icc 0 1)
        ≤ MeasureTheory.volume (⋃ α : Fin (n - 1) → Fin m,
            Metric.closedBall (f (c α)) ((k : ℝ) / (2 * (m : ℝ)))) :=
          MeasureTheory.measure_mono hcov
      _ ≤ ∑ α : Fin (n - 1) → Fin m,
            MeasureTheory.volume (Metric.closedBall (f (c α)) ((k : ℝ) / (2 * (m : ℝ)))) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ _α : Fin (n - 1) → Fin m,
            (ENNReal.ofReal (2 * ((k : ℝ) / (2 * (m : ℝ))))) ^ n := by
          refine Finset.sum_congr rfl fun α _ => ?_
          exact volume_closedBall_pi n (f (c α)) ((k : ℝ) / (2 * (m : ℝ))) hR
      _ = ((Fintype.card (Fin (n - 1) → Fin m) : ℕ) : ENNReal) *
            (ENNReal.ofReal ((k : ℝ) / (m : ℝ))) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 2
          field_simp
      _ = ENNReal.ofReal ((k : ℝ) ^ n / (m : ℝ)) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (k : ℝ) / (m : ℝ)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Nat.cast_pow, div_pow]
          have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [pow_succ]
          rw [hpow]
          have hm_ne : (m : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_rpos)
          field_simp [hm_ne, ne_of_gt hm_rpos]
  have htend : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal ((k : ℝ) ^ n / (m : ℝ)))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) ^ n))
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound⟩)

theorem domain_interior (n : ℕ) (hn : 0 < n) (U : Set (Fin n → ℝ))
    (hu : 0 < MeasureTheory.volume U)
    (h : ∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) :
    ∃ x : Fin n → ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U := by
  rcases h with ⟨s, hs, hfront⟩
  have hfront_zero : MeasureTheory.volume (frontier U) = 0 := by
    refine le_antisymm ?_ bot_le
    calc MeasureTheory.volume (frontier U)
        ≤ MeasureTheory.volume (⋃ f ∈ s, f '' Set.Icc 0 1) :=
          MeasureTheory.measure_mono hfront
      _ ≤ ∑ f ∈ s, MeasureTheory.volume (f '' Set.Icc 0 1) :=
          MeasureTheory.measure_biUnion_finset_le s _
      _ = 0 := by
          refine Finset.sum_eq_zero fun f hf => ?_
          rcases hs f hf with ⟨k, hkf⟩
          exact volume_lipschitz_image_Icc_eq_zero n hn f k hkf
  have hsub : U ⊆ interior U ∪ frontier U := by
    intro x hx
    have hcl : x ∈ closure U := subset_closure hx
    by_cases hi : x ∈ interior U
    · exact Or.inl hi
    · exact Or.inr ⟨hcl, hi⟩
  have hint_pos : 0 < MeasureTheory.volume (interior U) := by
    have hle : MeasureTheory.volume U ≤ MeasureTheory.volume (interior U) := by
      calc MeasureTheory.volume U
          ≤ MeasureTheory.volume (interior U ∪ frontier U) :=
            MeasureTheory.measure_mono hsub
        _ ≤ MeasureTheory.volume (interior U) + MeasureTheory.volume (frontier U) :=
            MeasureTheory.measure_union_le _ _
        _ = MeasureTheory.volume (interior U) := by
            rw [hfront_zero, add_zero]
    exact lt_of_lt_of_le hu hle
  have hne : (interior U).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, MeasureTheory.measure_empty] at hint_pos
    exact lt_irrefl 0 hint_pos
  rcases hne with ⟨x, hx⟩
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
  exact ⟨x, r, hr, hball.trans interior_subset⟩
end OgpKubBase

open OgpKub OgpKubBase Finset Filter Real

theorem Conjectures.Goldbach.Ogp04Kubilius : (
by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] (n : ℕ) (b : Module.Basis (Fin n) ℤ R), 0 < n →
    ∀ U : Set (Fin n → ℝ), Bornology.IsBounded U → MeasurableSet U → 0 < MeasureTheory.volume U →
    (∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    let L := Real.log X
    let V := Real.log L
    let y := X^(1/(100000*n*V))
    let B := fun z : R => (fun i => (b.repr z i : ℝ) / X^(1/(n : ℝ))) ∈ U
    ∀ (A : Ideal R) (β η : R), A ≠ ⊥ → (Ideal.absNorm A : ℝ) ≤ X^(1/4 : ℝ) →
    let S := {z : R | B z ∧ z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0}
    let I := {p : Ideal R | p ≠ ⊥ ∧ p.IsPrime ∧ (Ideal.absNorm p : ℝ) ≤ y}
    let v := fun (p : Ideal R) (z : R) (e : ℕ) => z ∈ p^e ∧ z ∉ p^(e+1)
    let H := fun (p : Ideal R) (i j : ℕ) =>
      if ∃ u : R, u-β ∈ A ∧ u ∈ p^i ∧ u+η ∈ p^j then
        (Ideal.absNorm A : ℝ)/Ideal.absNorm (A ⊓ (p^(max i j) : Ideal R)) else (0 : ℝ)
    let P := fun (p : Ideal R) (i j : ℕ) => H p i j-H p (i+1) j-H p i (j+1)+H p (i+1) (j+1)
    ∀ T : Finset (↥I → ℕ × ℕ),
    |((Set.ncard {z ∈ S | ∃ t ∈ T, ∀ p : ↥I, v p.val z (t p).1 ∧ v p.val (z+η) (t p).2} : ℝ)/S.ncard) -
    (∑ t ∈ T, ∏ᶠ p : ↥I, P p.val (t p).1 (t p).2)| ≤ C/L^10
) := by
  classical
  intro R _ _ _ n b hn U hU _ hv hb
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  obtain ⟨C,hC,reduce⟩ := reduction R
  obtain ⟨D,_,hd⟩ := k_erased b hn U hb
  obtain ⟨c,hc,ht⟩ := k_size b hn U hU (domain_interior n hn U hv hb)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and (ht.and ((k_scale hn).and (k_dom hn D c hc))))
  refine ⟨C,max N (exp 1),hC,?_⟩
  intro X hx L V y B A β η ha ha' S I v H P
  obtain ⟨hnx,hx'⟩ := max_le_iff.mp hx
  have hx0 := lt_of_lt_of_le (exp_pos 1) hx'
  have hx1 : 1 ≤ X := by linarith [exp_one_gt_d9]
  obtain ⟨hres,⟨T,hT,hl⟩,hsc,hdom⟩ := hN X hnx
  obtain ⟨hy,hy',hyx⟩ := hsc
  obtain ⟨he,he',hm⟩ := hdom
  obtain ⟨ht0,ht1⟩ := hm T.card hl
  let Q := primes R y
  let W := T.filter fun z => z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0
  have hw : S = ↑W := by
    ext z
    exact (show B z ∧ z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0 ↔ z ∈ W by
      unfold W;rw [mem_filter,hT])
  have hi : I = ↑Q := by
    ext p
    change (p ≠ ⊥ ∧ p.IsPrime ∧ (Ideal.absNorm p:ℝ) ≤ y) ↔ p ∈ primes R y
    rw [mem_primes]
    exact ⟨fun h => ⟨Ideal.prime_of_isPrime h.1 h.2.1,h.2.2⟩,
      fun h => ⟨h.1.ne_zero,Ideal.isPrime_of_prime h.1,h.2⟩⟩
  have hs : ∀ z ∈ W, z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0 := fun _ h => (mem_filter.mp h).2
  have hp (t : Q) := (mem_primes.mp t.property).1
  have hq : Q ⊆ primes R X := fun _ ht => mem_primes.mpr
    ⟨(mem_primes.mp ht).1,(mem_primes.mp ht).2.trans hy'⟩
  refine empirical ha hp hs hw hi (reduce X hx' Q hq A ha β η _ (emp_mono ..) ?_)
  intro a h
  let f (t : Q) := a (t,false)
  let g (t : Q) := a (t,true)
  let q : ↥Q → Ideal R := fun t => t.val
  let J := Joint A β η q (shifted A q β f) (shifted A q (β+η) g)
  let d := A * ∏ t : Q, q t ^ max (f t) (g t)
  have hin : Function.Injective q := Subtype.val_injective
  rw [emp_above ha hp hs]
  simp only [localH]
  rw [shifted_H ha hp hin β η f g]
  by_cases hj : ∃ z, J z
  · rw [ite_eq_left hj]
    obtain ⟨u,hu⟩ := hj
    have ht' : W.filter J = T.filter (fun z => z-u ∈ d ∧ z ≠ 0 ∧ z+η ≠ 0) := by
      ext z
      simp only [W,mem_filter]
      rw [← shifted_coset ha hp hin hu z]
      exact ⟨fun t => ⟨t.1.1,t.2,t.1.2.2⟩,fun t => ⟨⟨t.1,t.2.1.1,t.2.2⟩,t.2.1⟩⟩
    have hdz : d ≠ 0 := mul_ne_zero ha (prod_ne_zero_iff.mpr (fun t _ => pow_ne_zero _ (hp t).ne_zero))
    have hle : (Ideal.absNorm d:ℝ) ≤ X^(1/2:ℝ) :=
      k_norm hx0 hy hyx ha' (P := q) (fun t => (mem_primes.mp t.property).2) h
    have ha0 : 0 < (Ideal.absNorm A:ℝ) := by exact_mod_cast (gnorm_pos_iff A).mpr ha
    have hd0 : 0 < (Ideal.absNorm d:ℝ) := by exact_mod_cast (gnorm_pos_iff d).mpr hdz
    have hwa := (hres T hT A ha (ha'.trans (k_quarter hx1)) β η).trans ht1
    have hwd := (hres T hT d hdz hle u η).trans ht1
    rw [ht',← rate ha q a]
    exact ratio ha0 hd0 ht0 he he' hwa hwd
  · rw [ite_eq_right hj]
    have hzero : W.filter J = ∅ := eq_empty_iff_forall_notMem.mpr
      fun z hz => hj ⟨z,(mem_filter.mp hz).2⟩
    rw [hzero,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero]
    exact mul_nonneg he.le (major_nonneg ..)
