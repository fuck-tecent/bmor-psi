import Mathlib

open Finset Polynomial
namespace BC18

lemma rootsEq {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F]
    {θ : K} {s : ℕ} (hs : 1 ≤ s) (hlt : s ≤ (minpoly F θ).natDegree)
    (a b : Fin s → F)
    (he : ∏ i, (θ + algebraMap F K (a i)) = ∏ i, (θ + algebraMap F K (b i))) (c : F) :
    #{i | a i = c} = #{i | b i = c} := by
  let T (x : Fin s → F) := ∏ i, (X - C (-x i))
  have hm (x : Fin s → F) : IsMonicOfDegree (T x) s := by
    constructor
    · unfold T
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    · exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hp : T a = T b := by
    by_contra h
    have hz : aeval θ (T a - T b) = 0 := by
      simp [T, map_prod, he]
    have h1 := natDegree_le_of_dvd (minpoly.dvd F θ hz) (sub_ne_zero.mpr h)
    have h2 := IsMonicOfDegree.natDegree_sub_lt (by omega : s ≠ 0) (hm a) (hm b)
    omega
  have hc (x : Fin s → F) : (T x).roots.count (-c) = #{i | x i = c} := by
    unfold T
    rw [roots_prod _ _ (hm x).monic.ne_zero]
    simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.count_map]
    simp [eq_comm, Finset.card, Finset.filter]
  rw [← hc, ← hc, hp]

lemma energy {F : Type} [DecidableEq F] {s : ℕ} (t : F → ℤ)
    (ht : ∀ a b : Fin s → F, ∑ i, t (a i) = ∑ i, t (b i) →
      ∀ c, #{i | a i = c} = #{i | b i = c})
    (A : Finset ℤ) (ha : ∀ x ∈ A, ∃ a, t a = x) :
    #((Fintype.piFinset (fun _ : Fin s => A) ×ˢ
      Fintype.piFinset (fun _ : Fin s => A)).filter
        (fun p => univ.sum p.1 = univ.sum p.2)) ≤ s.factorial * A.card ^ s := by
  classical
  let U := Fintype.piFinset (fun _ : Fin s => A)
  let f (p : Equiv.Perm (Fin s) × (Fin s → ℤ)) := (p.2, p.2 ∘ p.1)
  apply le_trans (b := #((univ ×ˢ U).image f))
  · apply card_le_card
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy, he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    choose a ha' using fun i => ha (x i) (Fintype.mem_piFinset.mp hx i)
    choose b hb' using fun i => ha (y i) (Fintype.mem_piFinset.mp hy i)
    have hc := ht b a (by simp only [ha',hb']; exact he.symm)
    let e (c : F) : {i // b i = c} ≃ {i // a i = c} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hc])
    refine mem_image.mpr ⟨(Equiv.ofFiberEquiv e,x), mem_product.mpr ⟨mem_univ _,hx⟩, ?_⟩
    refine Prod.ext rfl ?_
    funext i
    change x (Equiv.ofFiberEquiv e i) = y i
    rw [← ha', Equiv.ofFiberEquiv_map e i, hb']
  · exact card_image_le.trans (by simp [U, Fintype.card_perm, Fintype.card_piFinset])

set_option maxHeartbeats 400000 in
theorem first : (letI := Classical.propDecidable;
(∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
   (h : ℕ) (θ : K) (g : Kˣ),
  2 ≤ h →
  Module.finrank F K = h →
  (minpoly F θ).natDegree = h →
  (∀ x : Kˣ, ∃ n : ℕ, g ^ n = x) →
  let q : ℕ := Fintype.card F
  (∃! d : F → ℕ, ∀ a : F, d a < q ^ h - 1 ∧ (g : K) ^ (d a) = θ + algebraMap F K a) ∧
  (∀ d : F → ℕ,
    (∀ a : F, d a < q ^ h - 1 ∧ (g : K) ^ (d a) = θ + algebraMap F K a) →
    Function.Injective d ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ h → ∀ (a b : Fin s → F),
      (Finset.univ.sum (fun i => d (a i))) % (q ^ h - 1) =
        (Finset.univ.sum (fun i => d (b i))) % (q ^ h - 1) →
      ∀ c : F,
        (Finset.univ.filter (fun i => a i = c)).card =
          (Finset.univ.filter (fun i => b i = c)).card) ∧
    (∀ (P : ℕ) [Fact (Nat.Prime P)],
      h * (q ^ h - 1) < P →
      ∀ (u : (ZMod P)ˣ) (v : ZMod P) (Y : ℤ),
        let t : F → ℤ := fun a =>
          Y + 2 * ((ZMod.val ((u : ZMod P) * (d a : ZMod P) + v) : ℕ) : ℤ)
        Function.Injective t ∧
        (∀ (s : ℕ), 1 ≤ s → s ≤ h →
          (∀ (a b : Fin s → F),
            Finset.univ.sum (fun i => t (a i)) = Finset.univ.sum (fun i => t (b i)) →
            ∀ c : F,
              (Finset.univ.filter (fun i => a i = c)).card =
                (Finset.univ.filter (fun i => b i = c)).card) ∧
          (∀ A : Finset ℤ,
            (∀ x ∈ A, ∃ a : F, t a = x) →
            ((Fintype.piFinset (fun _ : Fin s => A) ×ˢ
              Fintype.piFinset (fun _ : Fin s => A)).filter
              (fun p => Finset.univ.sum p.1 = Finset.univ.sum p.2)).card ≤
              Nat.factorial s * A.card ^ s)))))) := by
  classical
  intro F K _ _ _ _ _ h θ g hh hr hm hg q
  have ho : orderOf g = q ^ h - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (g := g) (by
      intro x
      obtain ⟨n,hn⟩ := hg x
      exact ⟨n, by simpa using hn⟩), Nat.card_eq_fintype_card, Fintype.card_units,
      Module.card_eq_pow_finrank (K := F) (V := K), hr]
  constructor
  · have hn (a : F) : θ + algebraMap F K a ≠ 0 := by
      intro he
      have e : θ = algebraMap F K (-a) := by rw [map_neg, eq_neg_iff_add_eq_zero]; exact he
      rw [e, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hm
      omega
    choose n en using fun a => hg (Units.mk0 _ (hn a))
    refine ⟨fun a => n a % orderOf g, fun a => ⟨ho ▸ Nat.mod_lt _ (orderOf_pos g), ?_⟩, ?_⟩
    · rw [← Units.val_pow_eq_pow_val, pow_mod_orderOf, en]; rfl
    · intro d hd
      funext a
      apply pow_injOn_Iio_orderOf (x := g)
      · exact (hd a).1.trans_eq ho.symm
      · exact Nat.mod_lt _ (orderOf_pos g)
      · change g ^ d a = g ^ (n a % orderOf g)
        rw [pow_mod_orderOf, en]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val, (hd a).2]; rfl)
  intro d hd
  have hi : Function.Injective d := by
    intro a b he
    apply (algebraMap F K).injective
    apply add_left_cancel (a := θ)
    rw [← (hd a).2, ← (hd b).2, he]
  have bh (s : ℕ) (hs : 1 ≤ s) (sh : s ≤ h) (a b : Fin s → F)
      (he : (∑ i, d (a i)) % (q ^ h - 1) = (∑ i, d (b i)) % (q ^ h - 1)) :=
    rootsEq (θ := θ) hs (sh.trans_eq hm.symm) a b (by
      simp only [← fun x => (hd x).2]
      rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
      rw [← ho] at he
      apply congrArg (fun x : Kˣ => (x : K))
      rw [← pow_mod_orderOf g (∑ i, d (a i)), he, pow_mod_orderOf])
  refine ⟨hi, bh, ?_⟩
  intro P _ hP u v Y t
  let z (x : F) := (u : ZMod P) * (d x : ZMod P) + v
  have back {m n : ℕ} (hm' : m < P) (hn' : n < P) (e : (m : ZMod P) = n) : m = n := by
    simpa only [ZMod.val_natCast_of_lt hm', ZMod.val_natCast_of_lt hn'] using congrArg ZMod.val e
  have small (a : F) : d a < P :=
    (hd a).1.trans_le ((Nat.le_mul_of_pos_left _ (by omega : 0 < h)).trans hP.le)
  constructor
  · intro a b he
    apply hi
    apply back (small a) (small b)
    apply mul_left_cancel₀ u.ne_zero
    apply add_right_cancel (b := v)
    change Y + 2 * (↑(z a).val : ℤ) = Y + 2 * (↑(z b).val : ℤ) at he
    change z a = z b
    apply ZMod.val_injective P
    omega
  intro s hs sh
  have bound (a : Fin s → F) : ∑ i, d (a i) < P := by
    refine lt_of_le_of_lt ?_ hP
    apply (sum_le_card_nsmul univ _ (q ^ h - 1) (fun i _ => (hd (a i)).1.le)).trans
    simpa using Nat.mul_le_mul_right (q ^ h - 1) sh
  have lift (a b : Fin s → F) (he : ∑ i, t (a i) = ∑ i, t (b i)) :
      ∑ i, d (a i) = ∑ i, d (b i) := by
    apply back (bound a) (bound b)
    have eq : (∑ i, ((z (a i)).val : ℤ)) = ∑ i, ((z (b i)).val : ℤ) := by
      change (∑ i, (Y + 2 * ((z (a i)).val : ℤ))) = ∑ i, (Y + 2 * ((z (b i)).val : ℤ)) at he
      simp only [sum_add_distrib, ← mul_sum] at he
      omega
    have eq' := congrArg (fun r : ℤ => (r : ZMod P)) eq
    simp only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val, z,
      sum_add_distrib, ← mul_sum] at eq'
    rw [Nat.cast_sum, Nat.cast_sum]
    exact mul_left_cancel₀ u.ne_zero (add_right_cancel eq')
  have ht := fun a b he => bh s hs sh a b (congrArg (fun n => n % (q ^ h - 1)) (lift a b he))
  refine ⟨ht, ?_⟩
  have ed : (fun a b : Fin s => Classical.propDecidable (a = b)) = instDecidableEqFin s := Subsingleton.elim _ _
  rw [ed]
  intro A hA
  convert energy t ht A hA using 4

section
variable {P : ℕ} [Fact (Nat.Prime P)]

lemma shift (I : Finset (ZMod P)) (x : ZMod P) :
    ∑ uv : (ZMod P)ˣ × ZMod P, (if (uv.1 : ZMod P) * x + uv.2 ∈ I then (1:ℝ) else 0) =
    ((P:ℝ)-1) * I.card := by
  rw [Fintype.sum_prod_type]
  have hu : 1 ≤ P := (Fact.out : Nat.Prime P).one_lt.le
  have aux (u : (ZMod P)ˣ) :
      (∑ v : ZMod P, if (u : ZMod P) * x + v ∈ I then (1:ℝ) else 0) = I.card := by
    rw [Fintype.sum_equiv (Equiv.addLeft ((u:ZMod P)*x)) (fun v => if (u:ZMod P)*x+v ∈ I then (1:ℝ) else 0)
      (fun y => if y ∈ I then (1:ℝ) else 0) (fun _ => rfl)]
    simp
  simp only [aux, sum_const, card_univ, Fintype.card_units, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub hu, Nat.cast_one]

lemma pair (I : Finset (ZMod P)) (x y : ZMod P) (hne : x ≠ y) :
    ∑ uv : (ZMod P)ˣ × ZMod P,
      (if (uv.1 : ZMod P)*x + uv.2 ∈ I then (1:ℝ) else 0) *
      (if (uv.1 : ZMod P)*y + uv.2 ∈ I then (1:ℝ) else 0) =
    (I.card:ℝ) * (I.card-1:ℝ) := by
  let f (z : ZMod P) : ℝ := if z ∈ I then 1 else 0
  have sf : ∑ z, f z = I.card := by simp [f]
  have perm (z : ZMod P) :
      ∑ u : (ZMod P)ˣ, f ((u:ZMod P)*(y-x)+z) = (I.card:ℝ) - f z := by
    rw [← sf, ← sum_erase_add univ f (mem_univ z), add_sub_cancel_right]
    have ne := sub_ne_zero.mpr (Ne.symm hne)
    refine sum_bij (fun u _ => (u:ZMod P)*(y-x)+z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _
      simp [mul_ne_zero u.ne_zero ne]
    · intro u _ v _ he
      exact Units.ext (mul_right_cancel₀ ne (add_right_cancel he))
    · intro w hw
      have nw := sub_ne_zero.mpr (mem_erase.mp hw).1
      refine ⟨Units.mk0 ((w-z)/(y-x)) (div_ne_zero nw ne), mem_univ _, ?_⟩
      simp [div_mul_cancel₀ _ ne]
  rw [Fintype.sum_prod_type]
  change (∑ u : (ZMod P)ˣ, ∑ v, f ((u:ZMod P)*x+v) * f ((u:ZMod P)*y+v)) = _
  calc
    _ = ∑ u : (ZMod P)ˣ, ∑ z, f z * f ((u:ZMod P)*(y-x)+z) := by
      refine sum_congr rfl fun u _ => Fintype.sum_equiv (Equiv.addLeft ((u:ZMod P)*x)) _ _ ?_
      intro v
      simp only [Equiv.coe_addLeft]
      ring_nf
    _ = ∑ z, f z * ((I.card:ℝ)-1) := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum, perm]
      unfold f
      split <;> simp
    _ = _ := by rw [← sum_mul, sf]

lemma moments (D I : Finset (ZMod P))
    (N : (ZMod P)ˣ × ZMod P → ℝ)
    (hn : ∀ uv, N uv = ↑(D.filter (fun x => (uv.1 : ZMod P)*x+uv.2 ∈ I)).card) :
    ∑ uv, N uv = (D.card:ℝ) * ((P-1:ℝ)*I.card) ∧
    ∑ uv, (N uv)^2 = (D.card:ℝ) * (((P:ℝ)-1)*I.card +
      ((D.card:ℝ)-1)*(I.card*((I.card:ℝ)-1))) := by
  let f (x : ZMod P) (uv : (ZMod P)ˣ × ZMod P) : ℝ :=
    if (uv.1 : ZMod P)*x+uv.2 ∈ I then 1 else 0
  have en (uv) : N uv = ∑ x ∈ D, f x uv := by rw [hn]; simp [f, sum_boole]
  have single (x) : ∑ uv, f x uv = ((P:ℝ)-1)*I.card := shift I x
  have double (x y) : ∑ uv, f x uv * f y uv =
      (if x = y then ((P:ℝ)-1)*I.card - I.card*((I.card:ℝ)-1) else 0) +
        I.card*((I.card:ℝ)-1) := by
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, sub_add_cancel, ← single x]
      apply sum_congr rfl
      intro uv _
      unfold f
      split <;> simp
    · rw [ite_eq_right h, zero_add]
      exact pair I x y h
  constructor
  · simp only [en]
    rw [sum_comm]
    simp [single]
  · have row (x) (hx : x ∈ D) : ∑ uv, f x uv * N uv =
        ((P:ℝ)-1)*I.card + ((D.card:ℝ)-1)*(I.card*((I.card:ℝ)-1)) := by
      simp only [en, mul_sum]
      rw [sum_comm]
      simp only [double, sum_add_distrib, sum_ite_eq, ite_eq_left hx, sum_const, nsmul_eq_mul]
      ring
    simp_rw [pow_two]
    conv_lhs => arg 2; ext uv; lhs; rw [en]
    simp only [sum_mul]
    rw [sum_comm]
    exact (sum_congr rfl row).trans (by rw [sum_const, nsmul_eq_mul])

end

lemma stats {α : Type} [Fintype α] (n : α → ℝ) (M K P : ℝ)
    (hk : 0 ≤ K) (hkp : K ≤ P) (hp : 1 < P) (hm : M = 0 ∨ 1 ≤ M)
    (hc : (Fintype.card α : ℝ) = (P-1)*P)
    (h1 : ∑ u, n u = M*((P-1)*K))
    (h2 : ∑ u, n u ^ 2 = M*((P-1)*K+(M-1)*(K*(K-1)))) :
    let m := (∑ u, n u) / (Fintype.card α : ℝ)
    let w := (∑ u, (n u - m)^2) / (Fintype.card α : ℝ)
    m = M*(K/P) ∧ w = M*(K/P)*(1-K/P)*((P-M)/(P-1)) ∧ w ≤ M/4 := by
  have p0 : 0 < P := by linarith
  have p1 : 0 < P-1 := by linarith
  intro m w
  have me : m = M*(K/P) := by unfold m; rw [h1,hc]; field_simp
  have ve : w = M*(K/P)*(1-K/P)*((P-M)/(P-1)) := by
    unfold w
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, h1, h2, hc, me]
    field_simp
    ring
  refine ⟨me,ve,?_⟩
  rw [ve]
  rcases hm with rfl|hm
  · simp
  have hn : 0 ≤ M*(K/P)*(1-K/P) := by
    exact mul_nonneg (mul_nonneg (by linarith) (div_nonneg hk p0.le)) (sub_nonneg.mpr ((div_le_one p0).mpr hkp))
  have hle : (P-M)/(P-1) ≤ 1 := (div_le_one p1).mpr (by linarith)
  calc
    _ ≤ M*(K/P)*(1-K/P)*1 := mul_le_mul_of_nonneg_left hle hn
    _ ≤ M/4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ M) (sq_nonneg (K/P-1/2))]

lemma simultaneous {α : Type} [Fintype α] [Nonempty α] {b : ℕ} (M : ℝ) (hm : 0 < M)
    (hb : (b:ℝ) < 4 * Real.sqrt M) (f : Fin b → α → ℝ)
    (hf : ∀ j, (∑ a, (f j a)^2) / (Fintype.card α : ℝ) ≤ M/4) :
    ∃ a, ∀ j, |f j a| < M ^ ((3:ℝ)/4) := by
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (M ^ ((3:ℝ)/4))^2 = Real.sqrt M * M := by
    rw [← Real.rpow_mul_natCast hm.le, Real.sqrt_eq_rpow, ← Real.rpow_add_one hm.ne']
    norm_num
  have hsum : (∑ a, ∑ j, (f j a)^2) < ∑ _ : α, (M ^ ((3:ℝ)/4))^2 := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_card_nsmul univ _ (M/4 * (Fintype.card α:ℝ))
      (fun j _ => (div_le_iff₀ hc).mp (hf j)))
    rw [sum_const, card_univ, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, he]
    nlinarith [mul_lt_mul_of_pos_right hb (mul_pos hm hc)]
  obtain ⟨a,_,ha⟩ := exists_lt_of_sum_lt hsum
  refine ⟨a, fun j => ?_⟩
  have h := lt_of_le_of_lt (single_le_sum (f := fun i => (f i a)^2)
    (fun i _ => sq_nonneg _) (mem_univ j)) ha
  rw [← sq_abs] at h
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h

theorem second : (letI := Classical.propDecidable;
(∀ (P : ℕ) [Fact (Nat.Prime P)] (D : Finset (ZMod P)),
  let Ω : Finset ((ZMod P)ˣ × ZMod P) := Finset.univ
  let N : Finset (ZMod P) → (ZMod P)ˣ × ZMod P → ℕ := fun I uv =>
    (D.filter (fun x => (uv.1 : ZMod P) * x + uv.2 ∈ I)).card
  (∀ I : Finset (ZMod P),
    let M : ℝ := (D.card : ℝ)
    let K : ℝ := (I.card : ℝ)
    let p : ℝ := K / (P : ℝ)
    let mean : ℝ := (Ω.sum (fun uv => (N I uv : ℝ))) / (Ω.card : ℝ)
    let var : ℝ := (Ω.sum (fun uv => ((N I uv : ℝ) - mean) ^ 2)) / (Ω.card : ℝ)
    mean = M * p ∧
    var = M * p * (1 - p) * (((P : ℝ) - M) / ((P : ℝ) - 1)) ∧
    var ≤ M / 4) ∧
  (1 ≤ D.card →
    ∀ (b : ℕ) (Is : Fin b → Finset (ZMod P)),
      (b : ℝ) < 4 * Real.sqrt (D.card : ℝ) →
      ∃ uv : (ZMod P)ˣ × ZMod P, ∀ j : Fin b,
        |(N (Is j) uv : ℝ) - (D.card : ℝ) * ((Is j).card : ℝ) / (P : ℝ)| <
          (D.card : ℝ) ^ ((3 : ℝ) / 4)))) := by
  intro P _ D
  have ed : (fun a b : ZMod P => Classical.propDecidable (a = b)) = ZMod.decidableEq P := Subsingleton.elim _ _
  rw [ed]
  intro Ω N
  have hp : 1 < P := (Fact.out : Nat.Prime P).one_lt
  have hc : (Fintype.card ((ZMod P)ˣ × ZMod P) : ℝ) = ((P:ℝ)-1)*P := by
    rw [Fintype.card_prod, Fintype.card_units, ZMod.card, Nat.cast_mul, Nat.cast_sub hp.le,
      Nat.cast_one]
  have main (I : Finset (ZMod P)) := id (by
    have hk : I.card ≤ P := by simpa [ZMod.card] using card_le_univ I
    have hm : (D.card:ℝ) = 0 ∨ 1 ≤ (D.card:ℝ) := by
      exact_mod_cast (show D.card = 0 ∨ 1 ≤ D.card by omega)
    have hn (uv) : (N I uv : ℝ) =
        ↑(D.filter (fun x => (uv.1 : ZMod P)*x+uv.2 ∈ I)).card := by
      unfold N
      congr 3
    have m := moments D I _ hn
    exact stats (fun uv => (N I uv : ℝ)) D.card I.card P (by positivity)
      (by exact_mod_cast hk) (by exact_mod_cast hp) hm hc m.1 m.2)
  constructor
  · intro I
    dsimp only [Ω]
    rw [card_univ]
    exact main I
  intro hd b Is hb
  apply simultaneous (D.card:ℝ) (by exact_mod_cast hd) hb
    (fun j uv => (N (Is j) uv : ℝ) - D.card * ((Is j).card:ℝ) / P)
  intro j
  have h := (main (Is j)).2.2
  rw [(main (Is j)).1, ← mul_div_assoc] at h
  exact h

end BC18

theorem Conjectures.Goldbach.Ms18BoseChowlaBhEnergyAndAffineEquidistribution : (letI := Classical.propDecidable;
(∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
   (h : ℕ) (θ : K) (g : Kˣ),
  2 ≤ h →
  Module.finrank F K = h →
  (minpoly F θ).natDegree = h →
  (∀ x : Kˣ, ∃ n : ℕ, g ^ n = x) →
  let q : ℕ := Fintype.card F
  (∃! d : F → ℕ, ∀ a : F, d a < q ^ h - 1 ∧ (g : K) ^ (d a) = θ + algebraMap F K a) ∧
  (∀ d : F → ℕ,
    (∀ a : F, d a < q ^ h - 1 ∧ (g : K) ^ (d a) = θ + algebraMap F K a) →
    Function.Injective d ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ h → ∀ (a b : Fin s → F),
      (Finset.univ.sum (fun i => d (a i))) % (q ^ h - 1) =
        (Finset.univ.sum (fun i => d (b i))) % (q ^ h - 1) →
      ∀ c : F,
        (Finset.univ.filter (fun i => a i = c)).card =
          (Finset.univ.filter (fun i => b i = c)).card) ∧
    (∀ (P : ℕ) [Fact (Nat.Prime P)],
      h * (q ^ h - 1) < P →
      ∀ (u : (ZMod P)ˣ) (v : ZMod P) (Y : ℤ),
        let t : F → ℤ := fun a =>
          Y + 2 * ((ZMod.val ((u : ZMod P) * (d a : ZMod P) + v) : ℕ) : ℤ)
        Function.Injective t ∧
        (∀ (s : ℕ), 1 ≤ s → s ≤ h →
          (∀ (a b : Fin s → F),
            Finset.univ.sum (fun i => t (a i)) = Finset.univ.sum (fun i => t (b i)) →
            ∀ c : F,
              (Finset.univ.filter (fun i => a i = c)).card =
                (Finset.univ.filter (fun i => b i = c)).card) ∧
          (∀ A : Finset ℤ,
            (∀ x ∈ A, ∃ a : F, t a = x) →
            ((Fintype.piFinset (fun _ : Fin s => A) ×ˢ
              Fintype.piFinset (fun _ : Fin s => A)).filter
              (fun p => Finset.univ.sum p.1 = Finset.univ.sum p.2)).card ≤
              Nat.factorial s * A.card ^ s))))) ∧
(∀ (P : ℕ) [Fact (Nat.Prime P)] (D : Finset (ZMod P)),
  let Ω : Finset ((ZMod P)ˣ × ZMod P) := Finset.univ
  let N : Finset (ZMod P) → (ZMod P)ˣ × ZMod P → ℕ := fun I uv =>
    (D.filter (fun x => (uv.1 : ZMod P) * x + uv.2 ∈ I)).card
  (∀ I : Finset (ZMod P),
    let M : ℝ := (D.card : ℝ)
    let K : ℝ := (I.card : ℝ)
    let p : ℝ := K / (P : ℝ)
    let mean : ℝ := (Ω.sum (fun uv => (N I uv : ℝ))) / (Ω.card : ℝ)
    let var : ℝ := (Ω.sum (fun uv => ((N I uv : ℝ) - mean) ^ 2)) / (Ω.card : ℝ)
    mean = M * p ∧
    var = M * p * (1 - p) * (((P : ℝ) - M) / ((P : ℝ) - 1)) ∧
    var ≤ M / 4) ∧
  (1 ≤ D.card →
    ∀ (b : ℕ) (Is : Fin b → Finset (ZMod P)),
      (b : ℝ) < 4 * Real.sqrt (D.card : ℝ) →
      ∃ uv : (ZMod P)ˣ × ZMod P, ∀ j : Fin b,
        |(N (Is j) uv : ℝ) - (D.card : ℝ) * ((Is j).card : ℝ) / (P : ℝ)| <
          (D.card : ℝ) ^ ((3 : ℝ) / 4)))) := ⟨BC18.first, BC18.second⟩
