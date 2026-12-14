import Conjectures.Goldbach.Ogp04ShortDifference.Base
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens

/-!
The box estimates and the boundary covering argument control residue
classes inside the given region. We apply the prime ideal Mertens bound
from Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens to obtain
the mean of the truncated prime counts up to a bounded error.
-/

namespace OgpSdIdeal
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
end OgpSdIdeal

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal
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
end OgpSdKub

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal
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
end OgpSdKub

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal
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
end OgpSdKub

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal Filter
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
end OgpSdKub

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal Filter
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
end OgpSdKub

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal Filter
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
end OgpSdKub

namespace OgpSdIdeal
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
end OgpSdIdeal

namespace OgpSd
noncomputable section
open Finset Real
open scoped Classical

def phase (k : ℤ) (t : ℝ) := Complex.exp ((k:ℂ) * Complex.I * (t:ℂ))
def bell (m V t : ℝ) := Complex.exp ((m:ℂ) * Complex.I * (t:ℂ) - (V:ℂ) * (t:ℂ)^2/2)
def cnt (a : Bool) (i : ℕ) : ℤ := if a then (i:ℤ) else if i = 0 then 0 else 1
def wt (q : ℝ) (M i : ℕ) : ℝ := q^i - if i = M then 0 else q^(i+1)
def localCF (q : ℝ) (M : ℕ) (a d : Bool) (t u : ℝ) : ℂ :=
  ((1-2*q:ℝ):ℂ) + ∑ i ∈ Icc 1 M, (wt q M i:ℂ) * (phase (cnt a i) t + phase (cnt d i) u)

def prob (q : ℝ) (M : ℕ) (z : ℕ × ℕ) : ℝ :=
  if z.1 = 0 then (if z.2 = 0 then 1-2*q else wt q M z.2)
  else if z.2 = 0 then wt q M z.1 else 0

variable {ι : Type} [Fintype ι]

def sample (ι : Type) [Fintype ι] (M : ℕ) :=
  Fintype.piFinset fun _ : ι => (range (M+1)) ×ˢ (range (M+1))
def mass (q : ι → ℝ) (M : ℕ) (v : ι → ℕ × ℕ) := ∏ i, prob (q i) M (v i)
def left (a : Bool) (v : ι → ℕ × ℕ) := ∑ i, cnt a (v i).1
def right (d : Bool) (v : ι → ℕ × ℕ) := ∑ i, cnt d (v i).2
def event (q : ι → ℝ) (M : ℕ) (a d : Bool) (G : ℤ → ℤ → Prop) :=
  ∑ v ∈ (sample ι M).filter (fun v => G (left a v) (right d v)), mass q M v

end
end OgpSd

namespace OgpSdKub
noncomputable section
open Finset UniqueFactorizationMonoid OgpSdIdeal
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
end OgpSdKub

namespace OgpSdKub
noncomputable section
open Finset OgpSdIdeal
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
end OgpSdKub

namespace OgpSd
noncomputable section
open Finset OgpSdIdeal OgpSdKub UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R]

def smallF (y : ℝ) (a : Bool) (z : R) : ℤ :=
  let D := (factors (Ideal.span ({z} : Set R))).filter (fun p : Ideal R => (Ideal.absNorm p : ℝ) ≤ y)
  ((if a then D.card else D.toFinset.card) : ℤ)

lemma zero_base (p : Ideal R) (z : R) : base ⊤ p z = 0 := by
  have h := base_le (⊤ : Ideal R) p z
  simpa only [OgpSdKub.val, ← Ideal.one_eq_top, normalizedFactors_one, Multiset.count_zero,
    Nat.le_zero] using h

variable [Module.Finite ℤ R]

lemma count_vector (y : ℝ) (a : Bool) {z : R} (hz : z ≠ 0) :
    smallF y a z = ∑ p : primes R y, cnt a (OgpSdKub.val (pr z) p.val) := by
  let D := (normalizedFactors (pr z)).filter (fun p : Ideal R => (Ideal.absNorm p:ℝ) ≤ y)
  have h0 : pr z ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hz
  have hsub (p : Ideal R) (hp : p ∈ D) : p ∈ primes R y := by
    obtain ⟨h1,h2⟩ := Multiset.mem_filter.mp hp
    exact mem_primes.mpr ⟨((mem_normalizedFactors_iff h0).mp h1).1,h2⟩
  have he (p : Ideal R) (hp : p ∈ primes R y) : D.count p = OgpSdKub.val (pr z) p :=
    Multiset.count_filter_of_pos (mem_primes.mp hp).2
  rw [smallF,factors_eq_normalizedFactors]
  change (if a then (D.card:ℤ) else (D.toFinset.card:ℤ)) = _
  rw [sum_coe_sort (primes R y) (fun p => cnt a (OgpSdKub.val (pr z) p))]
  have hr := sum_congr (s₁ := primes R y) rfl (fun p hp => congrArg (cnt a) (he p hp))
  rw [← hr]
  cases a
  · have hs : D.toFinset ⊆ primes R y := fun p hp => hsub p (Multiset.mem_toFinset.mp hp)
    rw [← sum_subset hs (f := fun p => cnt false (D.count p)) (by
      intro p _ h
      have hp : p ∉ D := by simpa using h
      simp [cnt,Multiset.count_eq_zero_of_notMem hp])]
    have hv (p : Ideal R) (hp : p ∈ D.toFinset) : cnt false (D.count p) = 1 := by
      have hh := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
      simp [cnt,hh.ne']
    rw [sum_congr rfl hv]
    simp
  · simp only [cnt,ite_true,← Nat.cast_sum,Multiset.sum_count_eq_card hsub]

lemma left_vector (y : ℝ) (a : Bool) {z : R} (hz : z ≠ 0) :
    left a (actual ⊤ 0 1 (fun p : primes R y => p.val) z) = smallF y a z := by
  simp only [left, actual, zero_base, Nat.sub_zero, count_vector y a hz]

lemma right_vector (y : ℝ) (a : Bool) {z : R} (hz : z+1 ≠ 0) :
    right a (actual ⊤ 0 1 (fun p : primes R y => p.val) z) = smallF y a (z+1) := by
  simp only [right, actual, zero_base, Nat.sub_zero, count_vector y a hz]

def target (ι : Type) [Fintype ι] (M : ℕ) (a d : Bool) (G : ℤ → ℤ → Prop) :=
  ((sample ι M).filter (fun v => G (left a v) (right d v))).image flatV

lemma in_target {ι : Type} [Fintype ι] {M : ℕ} (a d : Bool) (G : ℤ → ℤ → Prop)
    {v : ι → ℕ × ℕ} (hv : v ∈ sample ι M) :
    flatV v ∈ target ι M a d G ↔ G (left a v) (right d v) := by
  simp only [target,mem_image,flat_inj.eq_iff,exists_eq_right,mem_filter,hv,true_and]

lemma sample_large {ι : Type} [Fintype ι] {Z : Type} (T : Finset Z)
    (v : Z → ι → ℕ × ℕ) (k : ℕ) :
    ∃ M : ℕ, 2 ≤ M ∧ k ≤ M ∧ ∀ z ∈ T, v z ∈ sample ι M := by
  let b (z : Z) := univ.sup (fun i => max (v z i).1 (v z i).2)
  let M := max (max 2 k) (T.sup b)
  refine ⟨M,by unfold M;omega,by unfold M;omega,?_⟩
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  have hv : b z ≤ T.sup b := le_sup hz
  have hi : max (v z i).1 (v z i).2 ≤ b z :=
    le_sup (f := fun i => max (v z i).1 (v z i).2) (mem_univ i)
  unfold M
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

theorem emp_target (y : ℝ) {S : Finset R} {M : ℕ}
    (hs : ∀ z ∈ S, z ≠ 0 ∧ z+1 ≠ 0)
    (hM : ∀ z ∈ S, actual ⊤ 0 1 (fun p : primes R y => p.val) z ∈ sample (↥(primes R y)) M)
    (a d : Bool) (G : ℤ → ℤ → Prop) :
    emp ⊤ 0 1 (fun p : primes R y => p.val) S (hit (target (↥(primes R y)) M a d G)) =
      ((Set.ncard {z ∈ (↑S : Set R) | G (smallF y a z) (smallF y d (z+1))}:ℝ) / (↑S : Set R).ncard) := by
  let test (z : R) := G (smallF y a z) (smallF y d (z+1))
  have he : {z ∈ (↑S : Set R) | test z} = ↑(S.filter test) := by
    ext z
    simp
  change (∑ z ∈ S, hit _ (flatV (actual ⊤ 0 1 (fun p : primes R y => p.val) z))) / S.card =
    ((Set.ncard {z ∈ (↑S : Set R) | test z}:ℝ) / (↑S : Set R).ncard)
  rw [he,Set.ncard_coe_finset,Set.ncard_coe_finset]
  congr 1
  have hh : ((S.filter test).card:ℝ) = ∑ z ∈ S, if test z then 1 else 0 := by
    rw [← sum_filter]
    simp
  rw [hh]
  refine sum_congr rfl ?_
  intro z hz
  simp only [hit, in_target a d G (hM z hz), left_vector y a (hs z hz).1,
    right_vector y d (hs z hz).2, test]

end
end OgpSd

namespace OgpSd
noncomputable section
open Finset Real
open scoped Classical

open OgpSdKub

variable {R : Type} [CommRing R] [IsDedekindDomain R]

private lemma paired {p : Ideal R} (hp : Prime p) (i j : ℕ) :
    Event ⊤ 0 1 p i j ↔ i = 0 ∨ j = 0 := by
  constructor
  · rintro ⟨u,_,hu,hv⟩
    by_contra! h
    have h1 : u ∈ p := by simpa using Ideal.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr h.1) hu
    have h2 : u+1 ∈ p := by simpa using Ideal.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr h.2) hv
    have h3 : (1:R) ∈ p := by simpa using p.sub_mem h2 h1
    exact (Ideal.isPrime_of_prime hp).ne_top (top_unique (fun x _ => by simpa using p.mul_mem_left x h3))
  · rintro (rfl|rfl)
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩

variable [Module.Finite ℤ R]
private lemma axis {p : Ideal R} (hp : Prime p) (i j : ℕ) :
    localH ⊤ 0 1 p i j = if i = 0 ∨ j = 0 then (1 / (Ideal.absNorm p : ℝ))^(max i j) else 0 := by
  have hb (z : R) : base ⊤ p z = 0 := Nat.eq_zero_of_le_zero ((base_le _ _ _).trans
    (by simp [OgpSdKub.val,← Ideal.one_eq_top]))
  rw [localH,H_tail_eq (by exact top_ne_bot) hp,hb,hb,zero_add,zero_add]
  simp only [paired hp]

private lemma atom_axis (q : ℝ) {M : ℕ} (hm : 2 ≤ M) {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) :
    atom (fun x y => if x = 0 ∨ y = 0 then q^(max x y) else 0) M (i,j) = prob q M (i,j) := by
  have hm1 : 1 ≤ M := by omega
  rcases i with _|i <;> rcases j with _|j
  · simp [atom,diff2,boundedH,prob,hm1];ring
  · by_cases h : j+1 = M
    · simp [atom,diff2,boundedH,prob,wt,hm1,h,show M ≠ 0 by omega]
    · have h' : j+1+1 ≤ M := by omega
      simp [atom,diff2,boundedH,prob,wt,h,hj,h',hm1]
  · by_cases h : i+1 = M
    · simp [atom,diff2,boundedH,prob,wt,hm1,h,show M ≠ 0 by omega]
    · have h' : i+1+1 ≤ M := by omega
      simp [atom,diff2,boundedH,prob,wt,h,hi,h',hm1]
  · simp [atom,diff2,boundedH,prob]

lemma atom_prob {p : Ideal R} (hp : Prime p) {M : ℕ} (hm : 2 ≤ M) {v : ℕ × ℕ}
    (h1 : v.1 ≤ M) (h2 : v.2 ≤ M) :
    OgpSdKub.atom (OgpSdKub.localH ⊤ 0 1 p) M v = prob (1/(Ideal.absNorm p : ℝ)) M v := by
  rw [show localH ⊤ 0 1 p = _ from funext (fun i => funext (axis hp i))]
  exact atom_axis _ hm h1 h2

end
end OgpSd

namespace OgpSd
noncomputable section
open Finset OgpSdIdeal OgpSdKub Filter Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

private lemma sample_le {ι : Type} [Fintype ι] {M : ℕ} {v : ι → ℕ × ℕ}
    (h : v ∈ sample ι M) (i : ι) : (v i).1 ≤ M ∧ (v i).2 ≤ M := by
  obtain ⟨hi,hj⟩ := mem_product.mp (Fintype.mem_piFinset.mp h i)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hi),Nat.le_of_lt_succ (mem_range.mp hj)⟩

lemma model_target (y : ℝ) {M : ℕ} (hm : 2 ≤ M)
    (a d : Bool) (G : ℤ → ℤ → Prop) :
    model (fun t : primes R y => localH ⊤ 0 1 t.val) M
      (hit (target (↥(primes R y)) M a d G)) =
    event (fun t : primes R y => 1/(Ideal.absNorm t.val:ℝ)) M a d G := by
  let ι := ↥(primes R y)
  let F (t : ι) := localH ⊤ 0 1 t.val
  change (∑ v ∈ sample ι M, (∏ i, atom (F i) M (v i)) * hit (target ι M a d G) (flatV v)) = _
  rw [event,sum_filter]
  refine sum_congr rfl ?_
  intro v hv
  have ht : flatV v ∈ target ι M a d G ↔ G (left a v) (right d v) :=
    in_target a d G hv
  simp only [hit,mul_ite,mul_one,mul_zero]
  by_cases h : G (left a v) (right d v)
  · rw [ite_eq_left (ht.mpr h),ite_eq_left h]
    unfold OgpSd.mass
    refine prod_congr rfl ?_
    intro i _
    exact atom_prob (mem_primes.mp i.property).1 hm (sample_le hv i).1 (sample_le hv i).2
  · rw [ite_eq_right (mt ht.mp h),ite_eq_right h]

variable [CharZero R] [Module.Free ℤ R] {n : ℕ}

theorem short_compare (b : Module.Basis (Fin n) ℤ R) (hn : 0 < n)
    (U : Set (Fin n → ℝ)) (hU : Bornology.IsBounded U) (hv : 0 < MeasureTheory.volume U)
    (hb : ∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    let y := X^(1/(100000*n*Real.log (Real.log X)))
    let S := {z : R | (fun i => (b.repr z i : ℝ) / X^(1/(n:ℝ))) ∈ U ∧ z ≠ 0 ∧ z+1 ≠ 0}
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (a d : Bool) (G : ℤ → ℤ → Prop),
      |((Set.ncard {z ∈ S | G (smallF y a z) (smallF y d (z+1))}:ℝ)/S.ncard) -
        event (fun t : primes R y => 1/(Ideal.absNorm t.val:ℝ)) M a d G| ≤ C / (Real.log X)^10 := by
  obtain ⟨C,hC,compare⟩ := K_compare R
  obtain ⟨D,_,hd⟩ := k_erased b hn U hb
  obtain ⟨c,hc,ht⟩ := k_size b hn U hU (domain_interior n hn U hv hb)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (exp 1),hd,ht,k_scale hn,k_dom hn D c hc] with
    X hx' hres hsize hsc hdom
  intro y S
  have hx0 := lt_of_lt_of_le (exp_pos 1) hx'
  have hx1 : 1 ≤ X := by linarith [exp_one_gt_d9]
  obtain ⟨T,hT,hl⟩ := hsize
  obtain ⟨hy,hy',hyx⟩ := hsc
  obtain ⟨he,he',hm⟩ := hdom
  obtain ⟨ht0,ht1⟩ := hm T.card hl
  let A : Ideal R := ⊤
  let β : R := 0
  let η : R := 1
  have ha : A ≠ 0 := top_ne_bot
  have ha' : (Ideal.absNorm A:ℝ) ≤ X^(1/4:ℝ) := by
    rw [show A = 1 from Ideal.one_eq_top.symm,map_one,Nat.cast_one]
    exact Real.one_le_rpow hx1 (by norm_num)
  let Q := primes R y
  let W := T.filter fun z => z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0
  have hw : S = ↑W := by
    ext z
    simp only [S,W,Set.mem_ofPred_eq,mem_coe,mem_filter,hT,A,η,Submodule.mem_top,true_and]
  have hs : ∀ z ∈ W, z-β ∈ A ∧ z ≠ 0 ∧ z+η ≠ 0 := fun _ h => (mem_filter.mp h).2
  have hp (t : Q) := (mem_primes.mp t.property).1
  have hq : Q ⊆ primes R X := fun _ ht => mem_primes.mpr
    ⟨(mem_primes.mp ht).1,(mem_primes.mp ht).2.trans hy'⟩
  let k := ⌈1000 * log (log X)⌉₊
  obtain ⟨M,hM,hk,hval⟩ := sample_large W (actual A β η (fun t : Q => t.val)) k
  let F (t : Q) := localH A β η t.val
  have hr (a : ↥Q × Bool → ℕ) (h : a ∈ block (↥Q × Bool) k) :
      model F M (above a) = ∏ t, F t (a (t,false)) (a (t,true)) := by
    apply model_above
    intro i
    exact (in_rect.mp (mem_filter.mp h).1 i).trans hk
  have hn' := model_mono (h := F) (M := M) fun t => local_pos ha (hp t) β η M
  have hu : ∀ a ∈ block (↥Q × Bool) k,
      model F M (above a) ≤ major (fun p : Q => Ideal.absNorm p.val) a := by
    intro a h
    rw [hr a h]
    exact prod_le_prod₀ (fun _ _ => H_nonneg ..) (fun t _ => H_tail ha (hp t) β η _ _)
  refine ⟨M,hM,?_⟩
  intro a₀ d₀ G
  rw [hw,← emp_target y (S := W) (fun z hz => (hs z hz).2) hval,← model_target y hM]
  refine compare X hx' Q hq _ (model F M) (emp_mono ..) hn' (target (↥Q) M a₀ d₀ G)
    _ he.le le_rfl hu ?_
  intro a h
  rw [hr a h]
  let f (t : Q) := a (t,false)
  let g (t : Q) := a (t,true)
  let q : ↥Q → Ideal R := fun t => t.val
  let J := Joint A β η q (shifted A q β f) (shifted A q (β+η) g)
  let d := A * ∏ t : Q, q t ^ max (f t) (g t)
  have hin : Function.Injective q := Subtype.val_injective
  rw [emp_above ha hp hs]
  simp only [F,localH]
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

end
end OgpSd

namespace OgpSd
noncomputable section
open Finset OgpSdIdeal OgpSdKub Filter Real
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

open NumberField MaynardIdealMertens

variable (R) in
omit [Module.Free ℤ R] in
private lemma aEuler : ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    (∏ p ∈ primes R x, (1 - aq p)) ≤ C / log x := by
  obtain ⟨K,hf,hn,⟨e⟩⟩ := field_iso R
  obtain ⟨C,hC,x₀,hx₀,h⟩ := norm_prime_euler_bound_real K
  refine ⟨C,hC,x₀,hx₀,?_⟩
  intro x hx
  have h0 : 0 ≤ x := by linarith
  refine le_trans (le_of_eq ?_) (h x hx)
  refine prod_nbij' (Ideal.map e) (Ideal.map e.symm) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp',hm⟩ := mem_primes.mp hp
    have hh := prime_map e hp'
    refine (mem_boundedNormPrimes K).mpr ⟨hh.ne_zero,Ideal.isPrime_of_prime hh,?_⟩
    rw [norm_map e]
    exact Nat.le_floor hm
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := (mem_boundedNormPrimes K).mp hp
    refine mem_primes.mpr ⟨prime_map e.symm (Ideal.prime_of_isPrime h1 h2),?_⟩
    rw [norm_map e.symm]
    exact (Nat.le_floor_iff h0).mp h3
  · intro p _
    exact Ideal.map_of_equiv e
  · intro p _
    exact Ideal.map_of_equiv e.symm
  · intro p _
    rw [aq, one_div, norm_map e]

private lemma aLogBound {x : ℝ} (hx : x ≤ 1/2) :
    -log (1 - x) ≤ x + 2 * x^2 := by
  have hh := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - x by linarith))
  rw [log_inv] at hh
  refine hh.trans ?_
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]


omit [CharZero R] [Module.Free ℤ R] in
private lemma qbound {p : Ideal R} (hp : Prime p) : 0 ≤ aq p ∧ aq p ≤ 1/2 := by
  have hn : 2 ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast gnorm_prime_ge_two hp
  exact ⟨by unfold aq; positivity,one_div_le_one_div_of_le (by norm_num) hn⟩

variable (R) in
lemma mertens_short : ∃ D : ℝ, 1 ≤ D ∧ ∀ Y : ℝ, 2 ≤ Y →
    |(∑ p ∈ primes R Y, aq p)-log (log Y)| ≤ D ∧ (∑ p ∈ primes R Y, aq p ^ 2) ≤ D := by
  obtain ⟨C,hC,x₀,_,h⟩ := aEuler R
  obtain ⟨E,hE,he⟩ := atom_sq R
  obtain ⟨B,hb⟩ := k_log_upper R
  let D := 1 + |B| + |log (log x₀)| + |log C| + 2*E
  have hb' : B ≤ D := by
    unfold D
    linarith [le_abs_self B,abs_nonneg (log (log x₀)),abs_nonneg (log C)]
  have he' : E ≤ D := by
    unfold D
    linarith [abs_nonneg B,abs_nonneg (log (log x₀)),abs_nonneg (log C)]
  refine ⟨D,by unfold D; linarith [abs_nonneg B,abs_nonneg (log (log x₀)),abs_nonneg (log C)],?_⟩
  intro Y hY
  refine ⟨abs_le.mpr ⟨?_, by linarith only [hb _ hY,hb']⟩,(he _ hY).trans he'⟩
  have hl := log_pos (show 1 < Y by linarith)
  by_cases h₀ : x₀ ≤ Y
  · have hs (p) (hp : p ∈ primes R Y) : aq p ≤ 1/2 := (qbound (mem_primes.mp hp).1).2
    have hpos (p) (hp : p ∈ primes R Y) : 0 < 1 - aq p := by linarith [hs p hp]
    have hh := log_le_log (prod_pos hpos) (h Y h₀)
    rw [log_prod (fun p hp => (hpos p hp).ne'),log_div hC.ne' hl.ne'] at hh
    have hu := sum_le_sum (s := primes R Y) (fun p hp => aLogBound (hs p hp))
    rw [sum_neg_distrib,sum_add_distrib,← mul_sum] at hu
    unfold D
    linarith only [hu,hh,he _ hY,le_abs_self (log C),abs_nonneg (log (log x₀)),abs_nonneg B]
  · have hh := log_le_log hl (log_le_log (by linarith) (le_of_not_ge h₀))
    have hsum : 0 ≤ ∑ p ∈ primes R Y, aq p :=
      sum_nonneg (fun p hp => (qbound (mem_primes.mp hp).1).1)
    unfold D
    linarith only [hh,hsum,le_abs_self (log (log x₀)),abs_nonneg (log C),hE,abs_nonneg B]

private lemma halfV (n : ℕ) (hn : 0<n) (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ X : ℝ in atTop,
    let L := log X
    let V := log L
    let y := X^(1/(100000*n*V))
    let W := log (log y)
    1 ≤ W ∧ V ≤ 2*W ∧ 2*D ≤ W ∧ 1 ≤ V ∧ V ≤ L := by
  let c := 100000*(n:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hv := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hv.eventually (eventually_ge_atTop (4*D)),
    hv.eventually (eventually_ge_atTop (4*(log c + log 4)))] with X hx hv1 hv2
  intro L V y W
  change 4*D ≤ V at hv1
  change 4*(log c + log 4) ≤ V at hv2
  have hl : 0 < L := log_pos hx
  have hv' : 0 < V := by linarith
  have hw : W = V - (log c + log V) := by
    change log (log (X^(1/(c*V)))) = _
    rw [Real.log_rpow (by linarith : 0 < X),one_div,inv_mul_eq_div,log_div hl.ne'
      (mul_pos hc hv').ne',log_mul hc.ne' hv'.ne']
  have hq := log_le_sub_one_of_pos (show 0 < V/4 by positivity)
  rw [log_div hv'.ne' (by norm_num)] at hq
  have hL : V ≤ L-1 := log_le_sub_one_of_pos hl
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hv1,hv2,hq,hw,hD,hL]

variable (R) in
theorem slog (n : ℕ) (hn : 0<n) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ X : ℝ in atTop,
    let L := log X
    let V := log L
    let y := X^(1/(100000*n*V))
    let W := log (log y)
    let q := fun p : OgpSdIdeal.primes R y => 1/(Ideal.absNorm p.val:ℝ)
    1 ≤ W ∧ V ≤ 2*W ∧ 2*D ≤ W ∧ 1 ≤ V ∧ V ≤ L ∧ |(∑ i, q i)-W| ≤ D ∧
      (∑ i, q i^2) ≤ D ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1/2) := by
  obtain ⟨D,hD,h⟩ := mertens_short R
  refine ⟨D,hD,?_⟩
  filter_upwards [halfV n hn D hD,k_scale hn] with X hx hy
  intro L V y W q
  obtain ⟨h1,h2,h3,h4,h5⟩ := hx
  obtain ⟨ha,hb⟩ := h y hy.1
  rw [← sum_coe_sort (primes R y) aq] at ha
  rw [← sum_coe_sort (primes R y) (fun p => aq p ^ 2)] at hb
  exact ⟨h1,h2,h3,h4,h5,ha,hb,fun p => qbound (mem_primes.mp p.property).1⟩

end
end OgpSd
