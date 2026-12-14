import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Sieve

/-! Additive characters of binary polynomials via their linear exponents. -/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset

abbrev Lin := R →ₗ[F] F

def Ann (D : R) (l : Lin) : Prop := ∀ G : R, l (D * G) = 0

def Prim (D : R) (l : Lin) : Prop := ∀ A : R, Ann A l ↔ D ∣ A

def word (l : Lin) (i : ℕ) : F := l (X^(i+1))

def wordProd (m : ℕ) (w : ℕ → F) (c s : ℝ) : ℝ :=
  ∏ i ∈ range m, if w i = 0 then c else s

end PosSplit.Hamming

end

/-! Coprime decomposition of linear frequencies by their annihilators. -/

namespace PosSplit.Hamming
open Polynomial Finset

private theorem ann_dvd {D E : R} {l : Lin} (hl : Ann D l) (he : D ∣ E) :
    Ann E l := by
  obtain ⟨A, rfl⟩ := he
  intro G
  rw [mul_assoc, hl (A * G)]

theorem ann_add {D E : R} {l t : Lin} (hl : Ann D l) (ht : Ann E t) :
    Ann (D * E) (l + t) := by
  intro G
  rw [LinearMap.add_apply, ann_dvd hl (dvd_mul_right D E) G,
    ann_dvd ht (dvd_mul_left E D) G, add_zero]

private theorem lin_ext_of_coprime {D E : R} {l l' : Lin} (h : IsCoprime D E)
    (hl : Ann D l) (hl' : Ann D l') (he : ∀ z, l (E * z) = l' (E * z)) : l = l' := by
  obtain ⟨a, b, hab⟩ := h
  apply LinearMap.ext
  intro G
  have e : G = D * (a * G) + E * (b * G) := by linear_combination -G * hab
  calc
    l G = l (D * (a * G) + E * (b * G)) := congrArg l e
    _ = l' (D * (a * G) + E * (b * G)) := by
      rw [map_add, map_add, hl _, hl' _, he]
    _ = l' G := congrArg l' e.symm

theorem ann_add_inj {D E : R} {l l' t t' : Lin} (h : IsCoprime D E)
    (hl : Ann D l) (hl' : Ann D l') (ht : Ann E t) (ht' : Ann E t')
    (heq : l + t = l' + t') : l = l' ∧ t = t' := by
  have hll : l = l' := by
    apply lin_ext_of_coprime h hl hl'
    intro z
    simpa only [LinearMap.add_apply, ht z, ht' z, add_zero] using
      LinearMap.congr_fun heq (E * z)
  rw [hll] at heq
  exact ⟨hll, add_left_cancel heq⟩

private theorem prim_dvd_left {D E A : R} {l t : Lin}
    (h : IsCoprime D E) (hl : Prim D l) (ht : Ann E t) (ha : Ann A (l + t)) :
    D ∣ A := by
  refine h.dvd_of_dvd_mul_right ((hl (A * E)).mp ?_)
  intro G
  have hx := ha (E * G)
  rw [LinearMap.add_apply, mul_left_comm A E G, ht _, add_zero] at hx
  rwa [mul_assoc, mul_left_comm A]

theorem prim_add {D E : R} {l t : Lin} (h : IsCoprime D E)
    (hl : Prim D l) (ht : Prim E t) : Prim (D * E) (l + t) := by
  have hD := (hl D).mpr dvd_rfl
  have hE := (ht E).mpr dvd_rfl
  intro A
  constructor
  · intro ha
    exact h.mul_dvd (prim_dvd_left h hl hE ha)
      (prim_dvd_left h.symm ht hD (by rwa [add_comm]))
  · exact ann_dvd (ann_add hD hE)

private theorem prim_component {D E C : R} {u : Lin}
    (hc : D ∣ (1 - C)) (he : E ∣ C) (hu : Prim (D * E) u) :
    Prim D (u.comp (LinearMap.mul F R C)) := by
  intro A
  have heq : Ann A (u.comp (LinearMap.mul F R C)) ↔ Ann (C * A) u := by
    unfold Ann
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', mul_assoc]
  rw [heq, hu _]
  constructor
  · intro h
    have hx : D ∣ C * A := dvd_trans (dvd_mul_right D E) h
    have hy : D ∣ (1 - C) * A := dvd_mul_of_dvd_left hc _
    simpa only [← add_mul, sub_add_cancel, one_mul] using dvd_add hy hx
  · intro h
    rw [mul_comm C]
    exact mul_dvd_mul h he

theorem prim_add_surj {D E : R} {u : Lin} (h : IsCoprime D E) (hu : Prim (D * E) u) :
    ∃ l t : Lin, Prim D l ∧ Prim E t ∧ l + t = u := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨u.comp (LinearMap.mul F R (b * E)), u.comp (LinearMap.mul F R (a * D)),
    prim_component ?_ (dvd_mul_left E b) hu,
    prim_component ?_ (dvd_mul_left D a) (by rwa [mul_comm]), ?_⟩
  · rw [show 1 - b * E = a * D by linear_combination -hab]
    exact dvd_mul_left _ _
  · rw [show 1 - a * D = b * E by linear_combination -hab]
    exact dvd_mul_left _ _
  · apply LinearMap.ext
    intro G
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mul_apply', LinearMap.mul_apply', ← map_add, ← add_mul, add_comm (b * E),
      hab, one_mul]

theorem prim_add_unique {A D E : R} {l l' t t' : Lin}
    (hd : IsCoprime A D) (he : IsCoprime A E)
    (hl : Ann A l) (hl' : Ann A l') (ht : Prim D t) (ht' : Prim E t')
    (heq : l + t = l' + t') : Associated D E ∧ l = l' ∧ t = t' := by
  obtain ⟨hll, htt⟩ := ann_add_inj (hd.mul_right he) hl hl'
    ((ht (D * E)).mpr (dvd_mul_right _ _)) ((ht' (D * E)).mpr (dvd_mul_left _ _)) heq
  rw [htt] at ht
  exact ⟨associated_of_dvd_dvd ((ht E).mp ((ht' E).mpr dvd_rfl))
    ((ht' D).mp ((ht D).mpr dvd_rfl)), hll, htt⟩

theorem prim_of_ne_zero {p : R} {l : Lin} (hp : Irreducible p)
    (hl : Ann p l) (h : l ≠ 0) : Prim p l := by
  intro A
  refine ⟨fun ha => ?_, ann_dvd hl⟩
  by_contra hn
  exact h (lin_ext_of_coprime (hp.coprime_iff_not_dvd.mpr hn) hl
    (fun _ => rfl) ha)

private theorem selberg_subset_of_dvd {S T : Finset R} {A : R} {L : ℕ}
    (hS : S ∈ Selberg.sets A L) (hT : T ∈ Selberg.sets A L)
    (hd : (∏ p ∈ S, p) ∣ (∏ p ∈ T, p)) : S ⊆ T := by
  intro p hp
  have hirr := ((Selberg.mem_sets.mp hS).1 p hp).1
  obtain ⟨q, hq, hpq⟩ := (hirr.prime.dvd_finsetProd_iff (fun x => x)).mp
    (dvd_trans (dvd_prod_of_mem (fun x => x) hp) hd)
  have hqirr := ((Selberg.mem_sets.mp hT).1 q hq).1
  have hm : ∀ G : R, G ≠ 0 → G.Monic := by
    have hF : ∀ x : F, x ≠ 0 → x = 1 := by decide
    exact fun G hG => hF G.leadingCoeff (leadingCoeff_ne_zero.mpr hG)
  have heq := eq_of_monic_of_associated (hm _ hirr.ne_zero) (hm _ hqirr.ne_zero)
    (hirr.associated_of_dvd hqirr hpq)
  rwa [heq]

theorem selberg_prod_inj {S T : Finset R} {A : R} {L : ℕ}
    (hS : S ∈ Selberg.sets A L) (hT : T ∈ Selberg.sets A L)
    (eq : Associated (∏ p ∈ S, p) (∏ p ∈ T, p)) : S = T :=
  Finset.Subset.antisymm (selberg_subset_of_dvd hS hT eq.dvd)
    (selberg_subset_of_dvd hT hS eq.symm.dvd)

end PosSplit.Hamming

/-! The first two bounds apply uniformly. The third also uses the degree
remaining for the common prime factors in the square of the weight. -/

noncomputable section
namespace PosSplit.Selberg

def sharpCost (L d : ℕ) : ℝ :=
  min (min 1 (11/2 * (2:ℝ)^(-2*(d:ℝ)/3)))
    (3/2 * (2:ℝ)^(-3*(d:ℝ)/4 + (2*(L:ℝ)-d)/2))

end PosSplit.Selberg

end

/-!
A finite Selberg expansion over the binary polynomial ring.
We induct on a common set of eligible irreducibles. The two truncated weights
carry independent degree offsets m,n. This keeps the constant coefficient
exact even when a factor occurs in just one of the two weights. A positive
variable t measures the amount of degree left for duplicated factors.
-/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

private def wt (s : Finset R) (L m : ℕ) (G : R) : ℝ :=
  ∑ S ∈ s.powerset, if m + deg S ≤ L then ∏ p ∈ S, -(b p * a p G) else 0

def Bweight (M : R) (L : ℕ) (t : ℝ) : ℝ :=
  ∑ S ∈ sets M L, ∏ p ∈ S, b p * t^(p.natDegree + p.natDegree)

def price (t : ℝ) (p : R) : ℝ :=
  (2 + t^p.natDegree * (b p * (size p - 2))) * b p

private def den (s : Finset R) (L m n : ℕ) (t : ℝ) : ℝ :=
  ∑ S ∈ s.powerset, if m + deg S ≤ L ∧ n + deg S ≤ L then
    ∏ p ∈ S, b p * t^(p.natDegree + p.natDegree) else 0

private def cost (t : ℝ) (S : Finset R) : ℝ := ∏ p ∈ S, price t p

theorem price_nonneg {t : ℝ} (ht : 0 ≤ t) {p : R} (hp : Irreducible p) : 0 ≤ price t p :=
  mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (pow_nonneg ht _)
    (mul_nonneg (b_pos hp).le (sub_nonneg.mpr (two_le_size hp))))) (b_pos hp).le

private def value (s : Finset R) (c : Finset R → ℝ) (G : R) : ℝ :=
  ∑ S ∈ s.powerset, c S * ∏ p ∈ S, a p G

private structure Expansion (s : Finset R) (L m n : ℕ) (c : Finset R → ℝ) : Prop where
  first : c ∅ = den s L m n 1
  bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ S ⊆ s, |c S| * t^(2*L) ≤
    t^(m+n+deg S) * den s L m n t * cost t S
  support : ∀ S ⊆ s, 2*L < m + n + deg S → c S = 0
  eval : ∀ G : R, wt s L m G * wt s L n G = value s c G

variable {s S : Finset R} {p : R} {L m n : ℕ}

private theorem deg_ins (hp : p ∉ S) : deg (insert p S) = p.natDegree + deg S :=
  sum_insert hp

private theorem wt_ins (hp : p ∉ s) (L m : ℕ) (G : R) :
    wt (insert p s) L m G = wt s L m G + -(b p * a p G) * wt s L (m + p.natDegree) G := by
  unfold wt
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  rw [deg_ins he, ← add_assoc, prod_insert he, mul_ite, mul_zero]

private theorem den_ins (hp : p ∉ s) (L m n : ℕ) (t : ℝ) :
    den (insert p s) L m n t = den s L m n t + (b p * t^(p.natDegree + p.natDegree)) *
      den s L (m + p.natDegree) (n + p.natDegree) t := by
  unfold den
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  rw [deg_ins he, ← add_assoc, ← add_assoc, prod_insert he, mul_ite, mul_zero]

private theorem cost_nonneg (hs : ∀ p ∈ s, Irreducible p) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cost t s := prod_nonneg fun p hp => price_nonneg ht (hs p hp)

private theorem den_nonneg (hs : ∀ p ∈ s, Irreducible p) (L m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ den s L m n t := by
  apply sum_nonneg
  intro S hS
  split
  · exact prod_nonneg fun p hp => mul_nonneg (b_pos (hs p (mem_powerset.mp hS hp))).le
      (pow_nonneg ht _)
  · exact le_rfl

private theorem den_anti (hs : ∀ p ∈ s, Irreducible p) {i j : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hm : m ≤ i) (hn : n ≤ j) : den s L i j t ≤ den s L m n t := by
  apply sum_le_sum
  intro S hS
  have h : 0 ≤ ∏ p ∈ S, b p * t^(p.natDegree + p.natDegree) :=
    prod_nonneg fun p hp => mul_nonneg (b_pos (hs p (mem_powerset.mp hS hp))).le
      (pow_nonneg ht _)
  split_ifs <;> first | exact le_rfl | exact h | omega

private def combine (p : R) (x y z w : Finset R → ℝ) (S : Finset R) : ℝ :=
  if p ∈ S then
    b p * (b p * (size p - 2) * w (S.erase p) - y (S.erase p) - z (S.erase p))
  else x S + b p * w S

private theorem combine_in (x y z w : Finset R → ℝ) (hp : p ∉ S) :
    combine p x y z w (insert p S) = b p * (b p * (size p - 2) * w S - y S - z S) := by
  simp [combine, hp]

private theorem combine_out (x y z w : Finset R → ℝ) (hp : p ∉ S) :
    combine p x y z w S = x S + b p * w S := by simp [combine, hp]

private theorem combine_value (hp : p ∉ s) (x y z w : Finset R → ℝ) (G : R) :
    value (insert p s) (combine p x y z w) G =
      value s x G + b p * value s w G + a p G *
        (b p * (b p * (size p - 2) * value s w G - value s y G - value s z G)) := by
  unfold value
  rw [sum_powerset_insert hp]
  congr 1
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
    rw [combine_out _ _ _ _ he]
    ring
  · rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
    rw [combine_in _ _ _ _ he, prod_insert he]
    ring

private theorem local_identity (hir : Irreducible p) (G : R) (u v t r : ℝ) :
    (u + -(b p * a p G) * t) * (v + -(b p * a p G) * r) =
      u*v + b p * (t*r) + a p G * (b p * (b p * (size p - 2) * (t*r) - t*v - u*r)) := by
  linear_combination (b p)^2 * t * r * local_square p G +
    b p * t * r * b_mul_size_sub_one hir

private theorem local_bound (hir : Irreducible p) {u v w D Z t : ℝ} (hz : 0 ≤ Z)
    (hu : |u| * Z ≤ t^p.natDegree * D) (hv : |v| * Z ≤ t^p.natDegree * D)
    (hw : |w| * Z ≤ t^p.natDegree * t^p.natDegree * D) :
    |b p * (b p * (size p - 2) * w - u - v)| * Z ≤ t^p.natDegree * price t p * D := by
  have bp := (b_pos hir).le
  have h2 := sub_nonneg.mpr (two_le_size hir)
  rw [abs_mul, abs_of_nonneg bp, mul_assoc]
  have h₁ := (abs_sub (b p * (size p - 2) * w - u) v).trans
    (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul, abs_of_nonneg (mul_nonneg bp h2)] at h₁
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hz) bp).trans ?_
  rw [add_mul, add_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (mul_nonneg bp h2)) hu) hv)
      bp).trans_eq ?_
  unfold price
  ring

private theorem combine_expansion (hs : ∀ r ∈ s, Irreducible r)
    (hp : p ∉ s) (hir : Irreducible p) {x y z w : Finset R → ℝ}
    (hx : Expansion s L m n x)
    (hy : Expansion s L (m+p.natDegree) n y)
    (hz : Expansion s L m (n+p.natDegree) z)
    (hw : Expansion s L (m+p.natDegree) (n+p.natDegree) w) :
    Expansion (insert p s) L m n (combine p x y z w) := by
  have hp0 := (b_pos hir).le

  constructor
  · rw [combine_out _ _ _ _ (notMem_empty p), hx.first, hw.first, den_ins hp, one_pow, mul_one]
  · intro t ht ht' S hS
    have den_le : den s L m n t ≤ den (insert p s) L m n t := by
      rw [den_ins hp]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp0 (pow_nonneg ht _))
        (den_nonneg hs _ _ _ ht))
    by_cases he : p ∈ S
    · let T := S.erase p
      have hT : T ⊆ s := by
        intro r hr
        have ⟨h1,h2⟩ := mem_erase.mp hr
        exact (mem_insert.mp (hS h2)).resolve_left h1

      have hpt : p ∉ T := notMem_erase p S
      have hc := cost_nonneg (s:=T) (fun r hr => hs r (hT hr)) ht
      let D := t^(m+n+deg T) * den (insert p s) L m n t * cost t T
      have hbase {i j : ℕ} {c : Finset R → ℝ} (hi : m ≤ i) (hj : n ≤ j)
          (he : Expansion s L i j c) : |c T| * t^(2*L) ≤
            t^(i+j+deg T) * den (insert p s) L m n t * cost t T :=
        (he.bound t ht ht' T hT).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((den_anti hs ht hi hj).trans den_le)
            (pow_nonneg ht _)) hc)
      have hy' : |y T| * t^(2*L) ≤ t^p.natDegree * D :=
        (hbase (Nat.le_add_right _ _) le_rfl hy).trans_eq (by
          unfold D; simp only [pow_add]; ring)
      have hz' : |z T| * t^(2*L) ≤ t^p.natDegree * D :=
        (hbase le_rfl (Nat.le_add_right _ _) hz).trans_eq (by
          unfold D; simp only [pow_add]; ring)
      have hw' : |w T| * t^(2*L) ≤ t^p.natDegree * t^p.natDegree * D :=
        (hbase (Nat.le_add_right _ _) (Nat.le_add_right _ _) hw).trans_eq (by
          unfold D; simp only [pow_add]; ring)
      have heq : S = insert p T := (insert_erase he).symm
      rw [heq, combine_in _ _ _ _ hpt, deg_ins hpt]
      refine (local_bound hir (pow_nonneg ht _) hy' hz' hw').trans_eq ?_
      unfold D cost
      rw [prod_insert hpt]
      simp only [pow_add]
      ring
    · have hT : S ⊆ s := fun r hr => (mem_insert.mp (hS hr)).resolve_left
        (fun h => he (h ▸ hr))
      rw [combine_out _ _ _ _ he, den_ins hp]
      refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg ht _)).trans ?_
      rw [abs_mul, abs_of_nonneg hp0, add_mul, mul_assoc]
      refine (add_le_add (hx.bound t ht ht' S hT)
        (mul_le_mul_of_nonneg_left (hw.bound t ht ht' S hT) hp0)).trans_eq ?_
      simp only [pow_add]
      ring
  · intro S hS hdeg
    by_cases he : p ∈ S
    · let T := S.erase p
      have hT : T ⊆ s := by
        intro r hr
        have ⟨h1,h2⟩ := mem_erase.mp hr
        exact (mem_insert.mp (hS h2)).resolve_left h1
      have hpt : p ∉ T := notMem_erase p S
      have heq : S = insert p T := (insert_erase he).symm
      rw [heq, deg_ins hpt] at hdeg
      rw [heq, combine_in _ _ _ _ hpt, hy.support T hT (by omega),
        hz.support T hT (by omega), hw.support T hT (by omega)]
      ring
    · have hT : S ⊆ s := fun r hr => (mem_insert.mp (hS hr)).resolve_left
        (fun h => he (h ▸ hr))
      rw [combine_out _ _ _ _ he, hx.support S hT hdeg, hw.support S hT (by omega)]
      ring
  · intro G
    rw [combine_value hp, wt_ins hp, wt_ins hp, ← hx.eval, ← hy.eval, ← hz.eval, ← hw.eval]
    exact local_identity hir G _ _ _ _

private theorem expand_aux (s : Finset R) (hs : ∀ p ∈ s, Irreducible p) (L m n : ℕ) :
    ∃ c : Finset R → ℝ, Expansion s L m n c := by
  induction s using Finset.induction_on generalizing m n with
  | empty =>

    refine ⟨fun _ => den ∅ L m n 1, rfl, ?_, ?_, ?_⟩
    · intro t ht ht' S hS
      have he := subset_empty.mp hS
      subst S
      simp [den, deg, cost]
      split
      · simp only [abs_one,one_mul]
        exact pow_le_pow_of_le_one ht ht' (by omega)
      · simp
    · intro S hS hdeg
      have he := subset_empty.mp hS
      subst S
      simp [deg] at hdeg
      simp [den, deg]
      omega
    · intro G
      simp [den, wt, value, deg]
      split_ifs <;> first | omega | norm_num
  | @insert p s hp ih =>
    have hs' : ∀ r ∈ s, Irreducible r := fun r hr => hs r (mem_insert_of_mem hr)
    obtain ⟨x,hx⟩ := ih hs' m n
    obtain ⟨y,hy⟩ := ih hs' (m+p.natDegree) n
    obtain ⟨z,hz⟩ := ih hs' m (n+p.natDegree)
    obtain ⟨w,hw⟩ := ih hs' (m+p.natDegree) (n+p.natDegree)
    exact ⟨_,combine_expansion hs' hp (hs p (mem_insert_self _ _)) hx hy hz hw⟩

/-- Simultaneous bounds via a degree penalty, applied to one common expansion. -/
theorem V_sq_weight (M : R) (L : ℕ) : ∃ c : Finset R → ℝ, c ∅ = B M L ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ S ∈ sets M (2*L), |c S| * t^(2*L) ≤
      t^(deg S) * Bweight M L t * ∏ p ∈ S, price t p) ∧
    ∀ G : R, V M L G ^ 2 = ∑ S ∈ sets M (2*L), c S * ∏ p ∈ S, a p G := by
  let s := (sets M (2*L)).biUnion id
  have hs : ∀ p ∈ s, Irreducible p ∧ IsCoprime M p := by
    intro p hp
    obtain ⟨S,hS,h⟩ := mem_biUnion.mp hp
    exact (mem_sets.mp hS).1 p h
  have sub (S : Finset R) (h : S ∈ sets M (2*L)) : S ⊆ s :=
    fun _ hr => mem_biUnion.mpr ⟨S,h,hr⟩
  have he : (s.powerset.filter fun S => deg S ≤ L) = sets M L := by
    ext S
    rw [mem_filter, mem_powerset, mem_sets]
    constructor
    · exact fun h => ⟨fun p hp => hs p (h.1 hp), h.2⟩
    · exact fun h => ⟨sub S (mem_sets.mpr ⟨h.1, h.2.trans (by omega)⟩), h.2⟩

  have hb : den s L 0 0 1 = B M L := by
    rw [B, ← he, sum_filter, den]
    simp
  have hb' (t : ℝ) : den s L 0 0 t = Bweight M L t := by
    rw [Bweight, ← he, sum_filter, den]
    simp
  have hv (G : R) : wt s L 0 G = V M L G := by
    rw [V, ← he, sum_filter, wt]
    simp
  obtain ⟨c,hc⟩ := expand_aux s (fun p hp => (hs p hp).1) L 0 0
  refine ⟨c,hc.first.trans hb,fun t ht ht' S hS => ?_,fun G => ?_⟩
  · simpa only [zero_add, hb', cost] using hc.bound t ht ht' S (sub S hS)
  rw [sq, ← hv, hc.eval]
  symm
  refine sum_subset (fun S hS => mem_powerset.mpr (sub S hS)) ?_
  intro S hS hn
  have hsub := mem_powerset.mp hS
  have hd : ¬deg S ≤ 2 * L := fun h => hn (mem_sets.mpr ⟨fun p hp => hs p (hsub hp), h⟩)
  rw [hc.support S hsub (by omega), zero_mul]

end PosSplit.Selberg

end

/-! Pointwise prices for the ordinary and the degree-discounted expansion.
After taking third or fourth powers, all losses are concentrated at the
two irreducible cubics and the three irreducible quartics. -/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

variable {S : Finset R} {L : ℕ}

def discount : ℝ := (2:ℝ)^(-(1:ℝ)/2)

theorem discount_pos : 0 < discount := by unfold discount; positivity

theorem discount_sq : discount^2 = 1/2 := by
  unfold discount
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem discount_le : discount ≤ 3/4 := by
  nlinarith [discount_sq]

theorem discount_le_one : discount ≤ 1 := discount_le.trans (by norm_num)

private theorem prod_exception (hS : S ∈ sets (X * smallMod) L) {t c₃ c₄ : ℝ}
    {k m : ℕ} (ht : 0 ≤ t) (h₃ : 1 ≤ c₃) (h₄ : 1 ≤ c₄)
    (h : ∀ p ∈ S, (price t p)^k * size p^m ≤
      (if p.natDegree = 3 then c₃ else 1) * (if p.natDegree = 4 then c₄ else 1)) :
    (∏ p ∈ S, price t p)^k * ((2:ℝ)^deg S)^m ≤ c₃^2 * c₄^3 := by
  have h₁ : (∏ p ∈ S, (price t p)^k * size p^m) ≤
      ∏ p ∈ S, (if p.natDegree = 3 then c₃ else 1) *
        (if p.natDegree = 4 then c₄ else 1) := by
    refine Finset.prod_le_prod₀ ?_ h
    intro p hp
    have hi := ((mem_sets.mp hS).1 p hp).1
    exact mul_nonneg (pow_nonneg (price_nonneg ht hi) _)
      (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (two_le_size hi)) _)
  have hsz : (∏ p ∈ S, size p) = (2:ℝ)^deg S := prod_pow_eq_pow_sum S natDegree _
  rw [prod_mul_distrib, prod_pow, prod_pow, hsz] at h₁
  conv_rhs at h₁ => rw [prod_mul_distrib, ← prod_filter, ← prod_filter, prod_const, prod_const]
  exact h₁.trans (mul_le_mul (pow_le_pow_right₀ h₃ (degree_three_card hS))
    (pow_le_pow_right₀ h₄ (degree_four_card hS)) (by positivity) (by positivity))

private theorem price_upper {p : R} (hp : Irreducible p) {t : ℝ} (ht : 0 ≤ t) :
    price t p ≤ (2 + t^p.natDegree) * b p := by
  apply mul_le_mul_of_nonneg_right _ (b_pos hp).le
  exact add_le_add_right (mul_le_of_le_one_right (pow_nonneg ht _)
    (b_mul_size_sub_two_le hp)) _

private theorem price_one {p : R} (hp : Irreducible p) :
    price 1 p ≤ 3 * b p := by
  simpa only [one_pow, show (2:ℝ)+1 = 3 by norm_num] using
    price_upper hp (by norm_num : (0:ℝ) ≤ 1)

private theorem large_cube {x : ℝ} (hx : 32 ≤ x) :
    (3 * (x - 1)⁻¹)^3 * x^2 ≤ 1 := by
  have hx' : 0 < x - 1 := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x - 30 by linarith)]

private theorem large_fourth {x : ℝ} (hx : 32 ≤ x) :
    (9/4 * (x - 1)⁻¹)^4 * x^3 ≤ 1 := by
  have hx' : 0 < x - 1 := by linarith
  have h3 : 0 ≤ x^3 := by positivity
  field_simp
  nlinarith [mul_nonneg h3 (show 0 ≤ x - 30 by linarith)]

private theorem size_five {p : R} (h : 5 ≤ p.natDegree) : 32 ≤ size p :=
  (by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) h)

private theorem cube_cost {p : R} (hp : Irreducible p) (hd : 3 ≤ p.natDegree) :
    (price 1 p)^3 * size p^2 ≤
      (if p.natDegree = 3 then 22/5 else 1) * (if p.natDegree = 4 then 2 else 1) := by
  by_cases h3 : p.natDegree = 3
  · norm_num [price,b,size,h3]
  by_cases h4 : p.natDegree = 4
  · norm_num [price,b,size,h4]
  rw [ite_eq_right h3, ite_eq_right h4, one_mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (price_nonneg zero_le_one hp) (price_one hp) 3)
    (sq_nonneg (size p))).trans (large_cube (size_five (by omega)))

private theorem fourth_cost {p : R} (hp : Irreducible p) (hd : 3 ≤ p.natDegree) :
    (price discount p)^4 * size p^3 ≤
      (if p.natDegree = 3 then 13/2 else 1) * (if p.natDegree = 4 then 21/10 else 1) := by
  have h₁ := price_nonneg discount_pos.le hp
  by_cases h3 : p.natDegree = 3
  · have hb : price discount p ≤ (2 + 3/8 * (1/7 * (8 - 2))) * (1/7) := by
      norm_num [price,b,size,h3,pow_succ discount 2,discount_sq]
      linarith [discount_le]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ hb 4)
      (show 0 ≤ size p ^ 3 by unfold size; positivity)).trans ?_
    norm_num [size,h3]
  have hfour : discount^4 = 1/4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, discount_sq]
    norm_num
  by_cases h4 : p.natDegree = 4
  · norm_num [price,b,size,h4,hfour]
  rw [ite_eq_right h3, ite_eq_right h4, one_mul]
  have hdisc : discount^p.natDegree ≤ 1/4 :=
    (pow_le_pow_of_le_one discount_pos.le discount_le_one (by omega : 4 ≤ p.natDegree)).trans_eq hfour
  have hb : price discount p ≤ 9/4 * b p :=
    (price_upper hp discount_pos.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (b_pos hp).le)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ hb 4)
    (show 0 ≤ size p ^ 3 by unfold size; positivity)).trans (large_fourth (size_five (by omega)))

theorem price_uniform (hS : S ∈ sets (X * smallMod) L) :
    (∏ p ∈ S, price 1 p) ≤ min 1 (11/2 * (2:ℝ)^(-2 * (deg S : ℝ) / 3)) := by
  have hs (p : R) (hp : p ∈ S) : 0 ≤ price 1 p :=
    price_nonneg zero_le_one ((mem_sets.mp hS).1 p hp).1
  apply le_min
  · exact (Finset.prod_le_prod₀ hs (fun p hp => price_one ((mem_sets.mp hS).1 p hp).1)).trans
      ((prod_b_decay hS).trans (min_le_left _ _))
  · apply (pow_le_pow_iff_left₀ (prod_nonneg hs) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (-2 * (deg S : ℝ) / 3) * ((3:ℕ):ℝ) = -((deg S:ℝ) * ((2:ℕ):ℝ)) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact (prod_exception hS zero_le_one (by norm_num : (1:ℝ) ≤ 22/5)
      (by norm_num : (1:ℝ) ≤ 2) (fun p hp =>
        cube_cost ((mem_sets.mp hS).1 p hp).1 (three_le_degree hS hp))).trans (by norm_num)

theorem price_discount (hS : S ∈ sets (X * smallMod) L) :
    (∏ p ∈ S, price discount p) ≤ 9/2 * (2:ℝ)^(-3 * (deg S : ℝ) / 4) := by
  have hs (p : R) (hp : p ∈ S) : 0 ≤ price discount p :=
    price_nonneg discount_pos.le ((mem_sets.mp hS).1 p hp).1
  apply (pow_le_pow_iff_left₀ (prod_nonneg hs) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (-3 * (deg S : ℝ) / 4) * ((4:ℕ):ℝ) = -((deg S:ℝ) * ((3:ℕ):ℝ)) by push_cast; ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact (prod_exception hS discount_pos.le (by norm_num : (1:ℝ) ≤ 13/2)
    (by norm_num : (1:ℝ) ≤ 21/10) (fun p hp =>
      fourth_cost ((mem_sets.mp hS).1 p hp).1 (three_le_degree hS hp))).trans (by norm_num)

end PosSplit.Selberg

end

/-! The repeated prime factors of the expanded weight cost twice their
degree. Applying the discount bounds their total contribution by 4/3. -/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

private theorem discount_residue {d : ℕ} (hd : 3 ≤ d) :
    ((2:ℝ)^d - 1)⁻¹ ≤ (8/15:ℝ)^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h : 8 ≤ (2:ℝ)^d := by
      exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) hd)
    calc
      _ ≤ ((2:ℝ)^d - 1)⁻¹ * (8/15:ℝ) := by
        rw [pow_succ]
        have hx : 0 < (2:ℝ)^d - 1 := by linarith
        have hy : 0 < (2:ℝ)^d * 2 - 1 := by linarith
        field_simp
        linarith
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by norm_num)

private theorem cost_block {L : ℕ} {S : Finset R} (hS : S ∈ sets (X*smallMod) L) :
    (∏ p ∈ S, b p * discount^(p.natDegree + p.natDegree)) ≤ (4/15:ℝ)^deg S := by
  rw [deg, ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · exact fun p hp => mul_nonneg (b_pos ((mem_sets.mp hS).1 p hp).1).le
      (pow_nonneg discount_pos.le _)
  intro p hp
  rw [← two_mul, pow_mul, discount_sq]
  refine (mul_le_mul_of_nonneg_right (discount_residue (three_le_degree hS hp))
    (by positivity : 0 ≤ (1/2:ℝ)^p.natDegree)).trans_eq ?_
  rw [← mul_pow, show (8/15:ℝ) * (1/2) = 4/15 by norm_num]

private theorem degree_count (L d : ℕ) :
    ((sets (X*smallMod) L).filter (fun S => deg S = d)).card ≤ 2^d := by
  rw [← card_monics d]
  apply card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
  · intro S h
    obtain ⟨hs,hd⟩ := mem_filter.mp h
    exact mem_monics.mpr ⟨monicF (prod_ne_zero hs), (natDegree_prod_eq_deg hs).trans hd⟩
  intro S h T h' he
  exact Hamming.selberg_prod_inj (mem_filter.mp h).1 (mem_filter.mp h').1
    (Associated.of_eq he)

private theorem degree_total (L d : ℕ) :
    (∑ S ∈ (sets (X*smallMod) L).filter (fun S => deg S = d),
      ∏ p ∈ S, b p * discount^(p.natDegree + p.natDegree)) ≤ (8/15:ℝ)^d := by
  calc
    _ ≤ ∑ _S ∈ (sets (X*smallMod) L).filter (fun S => deg S = d), (4/15:ℝ)^d := by
      apply sum_le_sum
      intro S h
      obtain ⟨hs,hd⟩ := mem_filter.mp h
      exact (cost_block hs).trans_eq (by rw [hd])
    _ ≤ (2:ℝ)^d * (4/15:ℝ)^d := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree_count L d) (by positivity)
    _ = _ := by rw [← mul_pow, show (2:ℝ) * (4/15) = 8/15 by norm_num]

private theorem geometric_bound (n : ℕ) : ∑ i ∈ range n, (8/15:ℝ)^i ≤ 15/7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, pow_zero]
    linarith

theorem Bweight_discount (L : ℕ) : Bweight (X*smallMod) L discount ≤ 4/3 := by
  let J := (range (L+1)).image (fun i => i+3)
  have hmap : ∀ S ∈ sets (X*smallMod) L, deg S ∈ insert 0 J := by
    intro S hS
    by_cases he : S = ∅
    · simp [he,deg]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
    have hd := (three_le_degree hS hp).trans (deg_mem hp)
    have hL := (mem_sets.mp hS).2
    exact mem_insert_of_mem (mem_image.mpr ⟨deg S - 3,mem_range.mpr (by omega),by omega⟩)
  unfold Bweight
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum (fun d _ => degree_total L d)).trans ?_
  have hzero : 0 ∉ J := by simp [J]
  rw [sum_insert hzero, pow_zero, show J = _ from rfl,
    sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)]
  simp_rw [pow_add]
  rw [← sum_mul]
  linarith [geometric_bound (L+1)]

private theorem weighted_price (L d : ℕ) (B₀ : ℝ) :
    discount^d * (B₀/3) * (9/2 * (2:ℝ)^(-3*(d:ℝ)/4)) =
      B₀ * (3/2 * (2:ℝ)^(-3*(d:ℝ)/4 + (2*(L:ℝ)-d)/2)) * discount^(2*L) := by
  rw [discount, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  have h := Real.rpow_add (by norm_num : (0:ℝ) < 2)
    (-3*(d:ℝ)/4 + (2*(L:ℝ)-d)/2) (-(1:ℝ)/2 * (2*(L:ℝ)))
  rw [show -3*(d:ℝ)/4 + (2*(L:ℝ)-d)/2 + -(1:ℝ)/2 * (2*(L:ℝ)) =
    -(1:ℝ)/2 * d + -3*(d:ℝ)/4 by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2)] at h
  linear_combination B₀ * (3/2) * h

theorem V_sq_tail {L : ℕ} (hL : 19 ≤ L) :
    ∃ c : Finset R → ℝ, c ∅ = B (X*smallMod) L ∧
      (∀ S ∈ sets (X*smallMod) (2*L), |c S| ≤ B (X*smallMod) L * sharpCost L (deg S)) ∧
      ∀ G : R, V (X*smallMod) L G ^ 2 = ∑ S ∈ sets (X*smallMod) (2*L), c S * ∏ p ∈ S, a p G := by
  obtain ⟨c,h₀,hc,hval⟩ := V_sq_weight (X*smallMod) L
  refine ⟨c,h₀,?_,hval⟩
  intro S hS
  have hb := B_pos (X*smallMod) L
  rw [sharpCost, mul_min_of_nonneg _ _ hb.le]
  refine le_min ?_ ?_
  · have h := hc 1 zero_le_one le_rfl S hS
    simp only [one_pow,mul_one,one_mul,Bweight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (price_uniform hS) hb.le)
  · have hB : Bweight (X*smallMod) L discount ≤ B (X*smallMod) L / 3 := by
      have hx : (19:ℝ) ≤ L := by exact_mod_cast hL
      linarith [Bweight_discount L, B_small (by omega : 3 ≤ L)]
    have hn : 0 ≤ ∏ p ∈ S, price discount p := prod_nonneg fun p hp =>
      price_nonneg discount_pos.le ((mem_sets.mp hS).1 p hp).1
    apply (mul_le_mul_iff_left₀ (pow_pos discount_pos (2*L))).mp
    refine (hc discount discount_pos.le discount_le_one S hS).trans ?_
    rw [← weighted_price]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB (pow_nonneg discount_pos.le _))
      (price_discount hS) hn (mul_nonneg (pow_nonneg discount_pos.le _) (by positivity))

end PosSplit.Selberg

end
