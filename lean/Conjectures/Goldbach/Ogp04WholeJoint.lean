import Conjectures.Goldbach.Ogp04WholeJoint.Sieve

namespace OgpIjoint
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
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real Filter
open scoped Classical
variable {R : Type} [CommRing R]

def region {n : ℕ} (b : Module.Basis (Fin n) ℤ R) (U : Set (Fin n → ℝ)) (X : ℝ) :=
  {z : R | (fun i => (b.repr z i : ℝ) / X^(1/(n:ℝ))) ∈ U ∧ z ≠ 0 ∧ z+1 ≠ 0}

variable [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R] [Module.Finite ℤ R]

def RegionSpec (n : ℕ) (b : Module.Basis (Fin n) ℤ R) (U : Set (Fin n → ℝ))
    (T : ℕ → Finset R) : Prop :=
  ∃ Y : ℝ → ℕ, Tendsto Y atTop atTop ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℝ in atTop, region b U X ⊆ ↑(full (T (Y X))) ∧ (region b U X).Finite ∧
      (Y X : ℝ)^n ≤ K * (region b U X).ncard ∧
      Real.log (Real.log X) ≤ K * Real.log (Real.log (Y X : ℝ))

def RegionMain (S : Type) [CommRing S] [IsDedekindDomain S] [CharZero S]
    [Module.Free ℤ S] [Module.Finite ℤ S] : Prop :=
  ∀ (n : ℕ) (b : Module.Basis (Fin n) ℤ S), 0 < n → ∀ U : Set (Fin n → ℝ),
    Bornology.IsBounded U →
    (∃ x : Fin n → ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U) →
    ∀ (T : ℕ → Finset S) (c : ℝ) (H N : ℕ), (∀ y : ℕ, N ≤ y → BoxSpec (T y) n y c H b) →
    RegionSpec n b U T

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

section
variable {S : Type} [CommRing S] {n : ℕ}

private lemma lower_card (b : Module.Basis (Fin n) ℤ S) (U : Set (Fin n → ℝ))
    (x : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (hball : Metric.ball x (4*s) ⊆ U)
    (X : ℝ) (hf : (region b U X).Finite) (ht : 0 < X^(1/(n:ℝ)))
    (hst : 1 ≤ s * X^(1/(n:ℝ))) :
    (2*⌊s * X^(1/(n:ℝ))⌋₊+1)^n ≤ (region b U X).ncard + 2 := by
  let t := X^(1/(n:ℝ))
  let k := ⌊s*t⌋₊
  let o := b.equivFun.symm (fun i => ⌊x i*t⌋)
  let P := (coordBox b k).image (fun z => o + z)
  have hsub : (P : Set S) ⊆ insert 0 (insert (-1) (region b U X)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    by_cases h0 : o + w = 0
    · exact Or.inl h0
    by_cases h1 : o+w+1 = 0
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h1))
    refine Or.inr (Or.inr ⟨hball ?_,h0,h1⟩)
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
    intro i
    have ho : b.repr o i = ⌊x i*t⌋ := congrFun (b.equivFun.apply_symm_apply _) i
    simp only [map_add, Finsupp.add_apply, ho]
    exact translate_bound (x := x i) ht hst (Nat.floor_le (by linarith))
      _ ((mem_coordBox b k w).mp hw i)
  have h := Set.ncard_le_ncard hsub ((hf.insert _).insert _)
  rw [Set.ncard_coe_finset, show P.card = (2*k+1)^n by
    unfold P
    rw [card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_coordBox]] at h
  exact h.trans ((Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1))

private lemma upper_region (b : Module.Basis (Fin n) ℤ S) (U : Set (Fin n → ℝ))
    (M : ℝ) (hm : 1 ≤ M) (hu : U ⊆ Metric.closedBall 0 M)
    (X : ℝ) (ht : 0 < X^(1/(n:ℝ))) (Y : ℕ) (hy : M * X^(1/(n:ℝ)) ≤ Y)
    (z : S) (hz : z ∈ region b U X) :
    ∀ i, |b.repr z i| ≤ (Y:ℤ) := by
  have h := Metric.mem_closedBall.mp (hu hz.1)
  rw [dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)] at h
  intro i
  have h' := h i
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht] at h'
  exact_mod_cast h'.trans hy

end

private lemma cardinal_lower {n : ℕ} (hn : 0<n) (M s t : ℝ) (hm : 1 ≤ M)
    (hs : 0 < s) (ht : 1 ≤ t) (hst : 1 ≤ s*t) (N : ℕ)
    (hcard : (2*⌊s*t⌋₊+1)^n ≤ N+2) :
    (⌈M*t⌉₊:ℝ)^n ≤ (3 * ((M+1)/s)^n) * N := by
  let k := ⌊s*t⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hst)
  have h3 : 3 ≤ (2*k+1)^n :=
    le_trans (by omega : 3 ≤ 2*k+1) (le_self_pow₀ (by omega) hn.ne')
  have hcard' : (2*k+1)^n ≤ 3*N := by
    change (2*k+1)^n ≤ N+2 at hcard
    omega
  have hr : (2*(k:ℝ)+1)^n ≤ 3*N := by exact_mod_cast hcard'
  have hl : s*t ≤ 2*k+1 := by
    have hl' : s*t < (k:ℝ)+1 := Nat.lt_floor_add_one (s*t)
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ M*t by positivity)
  have hupper : (⌈M*t⌉₊:ℝ) ≤ ((M+1)/s)*(2*(k:ℝ)+1) := calc
    _ ≤ (M+1)*t := by linarith
    _ = ((M+1)/s)*(s*t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hupper n).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)

private lemma log_ratio {n : ℕ} (hn : 0<n) {X : ℝ} (hx : 1 < X) {y : ℝ}
    (hy : X^(1/(n:ℝ)) ≤ y) (hyl : 1 ≤ log (log y)) :
    log (log X) ≤ (n+1:ℝ)*log (log y) := by
  have hn' : (0:ℝ)<n := by positivity
  have hlog := Real.log_le_log (by positivity) hy
  rw [Real.log_rpow (by linarith), one_div, ← div_eq_inv_mul, div_le_iff₀ hn'] at hlog
  have hypos : 0 < log y := log_pos ((Real.one_lt_rpow hx (by positivity)).trans_le hy)
  have hu := log_le_log (log_pos hx) hlog
  rw [Real.log_mul hypos.ne' hn'.ne'] at hu
  nlinarith [Real.log_le_sub_one_of_pos hn', mul_le_mul_of_nonneg_left hyl hn'.le]

theorem region_main (S : Type) [CommRing S] [IsDedekindDomain S] [CharZero S]
    [Module.Free ℤ S] [Module.Finite ℤ S] : RegionMain S := by
  intro n b hn U hU hb T c H N hbox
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
  let t : ℝ→ℝ := fun X => X^(1/(n:ℝ))
  let Y : ℝ→ℕ := fun X => ⌈M*t X⌉₊
  have ht : Tendsto t atTop atTop := tendsto_rpow_atTop (by positivity)
  have hMpos : 0 < M := by linarith
  have hY : Tendsto Y atTop atTop := tendsto_nat_ceil_atTop.comp (ht.const_mul_atTop hMpos)
  have hlog : Tendsto (fun X => log (log (Y X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hY))
  let K := max (3 * ((M+1)/s)^n) ((n:ℝ)+1)
  refine ⟨Y,hY,K,by unfold K; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually (eventually_ge_atTop 1),
    (ht.const_mul_atTop hs).eventually (eventually_ge_atTop 1),
    hY.eventually (eventually_ge_atTop N), hlog.eventually (eventually_ge_atTop 1)]
      with X hx htx hst hy hly
  have htpos : 0 < t X := by linarith
  have hc' : M*t X ≤ (Y X : ℝ) := Nat.le_ceil _
  have hsub : region b U X ⊆ ↑(full (T (Y X))) := by
    intro z hz
    exact mem_filter.mpr ⟨(hbox (Y X) hy).2.1 z
      (upper_region b U M hM hu' X htpos (Y X) hc' z hz),hz.2⟩
  have hf := (full (T (Y X))).finite_toSet.subset hsub
  refine ⟨hsub,hf,?_,?_⟩
  · exact (cardinal_lower hn M s (t X) hM hs htx hst _
      (lower_card b U x s hs hball X hf htpos hst)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hty : t X ≤ (Y X:ℝ) := (le_mul_of_one_le_left htpos.le hM).trans hc'
    exact (log_ratio hn hx hty hly).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

end
end OgpIjoint

namespace OgpIjoint
noncomputable section
open Finset Real Filter UniqueFactorizationMonoid
open scoped Classical

def BoxConcentration : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
    [Module.Finite ℤ R] (n : ℕ) (b : Module.Basis (Fin n) ℤ R), 0 < n →
    ∃ T : ℕ → Finset R, ∃ c : ℝ, 0 < c ∧ ∃ H N : ℕ, ∀ X : ℕ, N ≤ X →
      BoxSpec (T X) n X c H b ∧ finalBound (T X) n X c

def InteriorBall : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ U : Set (Fin n → ℝ), 0 < MeasureTheory.volume U →
    (∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ x : Fin n → ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U

def Regions : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
    [Module.Finite ℤ R], RegionMain R

private lemma restrict_count {R : Type} {S : Set R} {T : Finset R} (hs : S ⊆ ↑T)
    (P : R → Prop) [DecidablePred P] :
    (({z ∈ S | P z}.ncard : ℕ):ℝ) ≤ ((T.filter P).card:ℝ) := by
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
  exact fun z hz => mem_filter.mpr ⟨hs hz.1, hz.2⟩

private lemma restricted_density {a b L M c K u : ℝ} (hc : 0 < c) (hk : 0 < K)
    (hL : 0 < L) (hM : 0 < M) (hb : 0 < b) (hab : a ≤ c * u / M)
    (hu : u ≤ K * b) (hLM : L ≤ (K+1) * M) :
    a / b ≤ c*K*(K+1) / L := by
  rw [div_le_div_iff₀ hb hL]
  calc
    a * L ≤ (c * (K*b) / M) * L :=
      mul_le_mul_of_nonneg_right (hab.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hc.le) hM.le)) hL.le
    _ ≤ (c * (K*b) / M) * ((K+1)*M) := mul_le_mul_of_nonneg_left hLM (by positivity)
    _ = c * K * (K+1) * b := by field_simp

private lemma region_concentration (hbox : BoxConcentration) (hregion : Regions)
    (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] (n : ℕ)
    (b : Module.Basis (Fin n) ℤ R) (hn : 0 < n) (U : Set (Fin n → ℝ))
    (hu : Bornology.IsBounded U)
    (hball : ∃ x : Fin n → ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      let S := region b U X
      ∀ a d : Bool,
      (∀ i j : ℤ, (({z ∈ S | om a (pr z) = i ∧ om d (pr (z+1)) = j}.ncard:ℝ) / S.ncard) ≤
        C / log (log X)) ∧
      (∀ i : ℤ, (({z ∈ S | om d (pr (z+1)) - om a (pr z) = i}.ncard:ℝ) / S.ncard) ≤
        C / sqrt (log (log X))) := by
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  obtain ⟨T,c,hc,H,N,hT⟩ := hbox R n b hn
  obtain ⟨Y,hY,K,hK,hR⟩ := hregion R n b hn U hu hball T c H N (fun y hy => (hT y hy).1)
  have hh := (hR.and (hY.eventually (eventually_ge_atTop (max 4 N)))).and
    (eventually_ge_atTop (exp 2))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hh
  refine ⟨c*K*(K+1),X₀,by positivity,?_⟩
  intro X hX S a d
  obtain ⟨⟨⟨hsub,_,hy,hlog⟩,hy'⟩,hex⟩ := hX₀ X hX
  obtain ⟨hy4,hyn⟩ := max_le_iff.mp hy'
  obtain ⟨hj,hd⟩ := (hT (Y X) hyn).2 a d
  have hy0 : 0 < (Y X:ℝ) := by exact_mod_cast (show 0 < Y X by omega)
  have hb : 0 < (S.ncard:ℝ) := by
    have hp : 0 < K * (S.ncard:ℝ) := (pow_pos hy0 n).trans_le hy
    exact pos_of_mul_pos_right hp hK.le
  have hL : 0 < log (log X) := by
    have hh' := log_le_log (exp_pos _) hex
    rw [log_exp] at hh'
    exact log_pos (by linarith)
  have hM := ll_four hy4
  constructor
  · intro i j
    exact restricted_density hc hK hL hM hb ((restrict_count hsub _).trans (hj i j))
      hy (hlog.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM.le))
  · intro i
    refine restricted_density hc hK (sqrt_pos.mpr hL) (sqrt_pos.mpr hM) hb
      ((restrict_count hsub _).trans (hd i)) hy ((sqrt_le_sqrt hlog).trans ?_)
    rw [sqrt_mul hK.le]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [sq_nonneg K]⟩) (sqrt_nonneg _)

private lemma count_as_om {R : Type} [CommRing R] [IsDedekindDomain R] (a : Bool) (z : R) :
    (if a then (factors (Ideal.span ({z} : Set R))).card
      else (factors (Ideal.span ({z} : Set R))).toFinset.card : ℤ) = om a (pr z) := by
  rw [factors_eq_normalizedFactors]
  cases a <;> rfl

theorem joint_end (hbox : BoxConcentration) (hball : InteriorBall) (hregion : Regions) :
    (by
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
        let S := {z : R | B z ∧ z ≠ 0 ∧ z+1 ≠ 0}
        let _W := Real.log (Real.log y)
        let F := fun (a : Bool) (z : R) =>
          let D := (UniqueFactorizationMonoid.factors (Ideal.span ({z} : Set R)))
          ((if a then D.card else D.toFinset.card) : ℤ)
        ∀ (a d : Bool) (i j : ℤ), ((Set.ncard {z ∈ S | F a z = i ∧ F d (z+1) = j} : ℝ)/S.ncard) ≤ C/V^(1 : ℝ)) := by
  intro R _ _ _ n b hn U hu _ hvol hfr
  obtain ⟨C,X₀,hC,hx⟩ := region_concentration hbox hregion R n b hn U hu
    (hball n hn U hvol hfr)
  refine ⟨C,X₀,hC,?_⟩
  intro X hX L V y B S W F a d
  dsimp only [F]
  simp only [count_as_om, Real.rpow_one]
  exact (hx X hX a d).1


end
end OgpIjoint

namespace OgpIjoint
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
end OgpIjoint

namespace OgpIjoint
open Real

theorem box_conc : BoxConcentration := by
  intro R _ _ _ _ _ n b hn
  obtain ⟨T,c,hc,H,N,hbox⟩ := box_main n b hn
  obtain ⟨A,K,ha,hk,hb⟩ := bound_main n b c H (raw_main n b hn c hc H)
  obtain ⟨B,N',hpre⟩ := prefix_main n b c H A ha
  obtain ⟨C,hc',hat⟩ := atom_main R
  obtain ⟨L,_,hf⟩ := union_main n A K C B ha hk hc' hat
  refine ⟨T,max c L,lt_of_lt_of_le hc (le_max_left _ _),H,max N (max N' 4),?_⟩
  intro X hx
  obtain ⟨hN,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hN',hx4⟩ := max_le_iff.mp hx'
  have ht := hbox X hN
  have hg := hf X hx4 _ (hpre X hN' _ ht) (hb X hx4 _ ht)
  refine ⟨⟨ht.1,ht.2.1,?_⟩,?_⟩
  · intro d hd hdl a
    exact (ht.2.2 d hd hdl a).trans (by gcongr;exact le_max_left _ _)
  · intro i j
    have hl := ll_four hx4
    constructor
    · intro u v
      exact ((hg i j).1 u v).trans (by gcongr;exact le_max_right _ _)
    · intro m
      exact ((hg i j).2 m).trans (by gcongr;exact le_max_right _ _)

end OgpIjoint

theorem Conjectures.Goldbach.Ogp04WholeJoint : (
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
    let S := {z : R | B z ∧ z ≠ 0 ∧ z+1 ≠ 0}
    let _W := Real.log (Real.log y)
    let F := fun (a : Bool) (z : R) =>
      let D := (UniqueFactorizationMonoid.factors (Ideal.span ({z} : Set R)))
      ((if a then D.card else D.toFinset.card) : ℤ)
    ∀ (a d : Bool) (i j : ℤ), ((Set.ncard {z ∈ S | F a z = i ∧ F d (z+1) = j} : ℝ)/S.ncard) ≤ C/V^(1 : ℝ)
) := by
  show (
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
    let S := {z : R | B z ∧ z ≠ 0 ∧ z+1 ≠ 0}
    let W := Real.log (Real.log y)
    let F := fun (a : Bool) (z : R) =>
      let D := (UniqueFactorizationMonoid.factors (Ideal.span ({z} : Set R)))
      ((if a then D.card else D.toFinset.card) : ℤ)
    ∀ (a d : Bool) (i j : ℤ), ((Set.ncard {z ∈ S | F a z = i ∧ F d (z+1) = j} : ℝ)/S.ncard) ≤ C/V^(1 : ℝ)
  )
  exact OgpIjoint.joint_end OgpIjoint.box_conc OgpIjoint.domain_interior OgpIjoint.region_main
