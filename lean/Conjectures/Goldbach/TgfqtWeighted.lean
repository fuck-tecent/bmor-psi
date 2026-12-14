import Mathlib
import Conjectures.Goldbach.TgfqtMonics
import Conjectures.Goldbach.TgfqtProgression
import Conjectures.Goldbach.TgfqtDrop
import Conjectures.Goldbach.TgfqtSplit
import Conjectures.Goldbach.TgfqtShort
import Conjectures.Goldbach.TgfqtLong
import Conjectures.Goldbach.TgfqtMainTerm

noncomputable section
open scoped Classical
open Finset
namespace WeightedPair

lemma absorb {q d : ℝ} (hq : 1 < q) (hd : 0 < d) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      (n : ℝ)^k * q ^ ((1-d) * n) ≤ A * q ^ ((1-d/2) * n) := by
  have hq0 := zero_lt_one.trans hq
  have hr : 1 < q ^ (d/2) := Real.one_lt_rpow hq (by positivity)
  obtain ⟨D,hD⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k hr).bddAbove_range
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hn : (n : ℝ)^k / (q ^ (d/2))^n ≤ max D 1 :=
    (hD (Set.mem_range_self n)).trans (le_max_left _ _)
  have h := (div_le_iff₀ (by positivity : 0 < (q ^ (d/2))^n)).mp hn
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q ^ ((1-d) * n))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
  congr 2
  ring

lemma finsum_ite {α : Type} (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ᶠ x, if P x then f x else 0) = ∑ᶠ x ∈ {a | P a}, f x := by
  rw [finsum_mem_def]
  congr 1
  funext x
  by_cases hx : P x
  · exact (ite_eq_left hx).trans (Set.indicator_of_mem (show x ∈ {a | P a} from hx) f).symm
  · exact (ite_eq_right hx).trans (Set.indicator_of_notMem (show x ∉ {a | P a} from hx) f).symm

lemma restrict_error {α : Type} (M R N : α → Prop) [DecidablePred M] [DecidablePred R]
    [DecidablePred N] (F G : α → ℝ) (e : α → α)
    (hfin : {x | M x}.Finite) (he : Set.BijOn e {x | M x} {x | N x})
    (hf : ∀ x, 0 ≤ F x) (hfg : ∀ x, F x = G (e x))
    {X D T : ℝ}
    (hbad : (∑ᶠ x, if M x ∧ ¬R x then F x else 0) < D)
    (hall : |(∑ᶠ x, if N x then G x else 0) - X| ≤ T) :
    |(∑ᶠ x, if M x ∧ R x then F x else 0) - X| ≤ T + D := by
  have hb : 0 ≤ (∑ᶠ x, if M x ∧ ¬R x then F x else 0) :=
    finsum_nonneg fun x => by split; exact hf x; exact le_rfl
  rw [finsum_ite] at hall hbad hb ⊢
  have hbije := finsum_mem_eq_of_bijOn (f := F) (g := G) e he (fun x _ => hfg x)
  have hu : {x | M x} = {x | M x ∧ R x} ∪ {x | M x ∧ ¬ R x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hdis : Disjoint {x | M x ∧ R x} {x | M x ∧ ¬R x} :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  rw [← hbije, hu, finsum_mem_union hdis (hfin.subset fun _ h => h.1)
    (hfin.subset fun _ h => h.1)] at hall
  rw [abs_le] at hall ⊢
  constructor <;> linarith

lemma weight_error {α : Type} (M R : α → Prop) [DecidablePred M] [DecidablePred R]
    (w F phi : α → ℝ) (Q E : ℝ)
    (hm : {x | M x}.Finite) (hE : 0 ≤ E)
    (h : ∀ x, M x → R x → |w x * (F x - Q / phi x)| ≤ E) :
    |(∑ᶠ x, if M x ∧ R x then w x * F x else 0) -
      (∑ᶠ x, if M x ∧ R x then w x / phi x else 0) * Q| ≤
      ({x | M x}.ncard : ℝ) * E := by
  have hs : {x | M x ∧ R x}.Finite := hm.subset fun _ hx => hx.1
  rw [finsum_ite, finsum_ite, finsum_mem_eq_finite_toFinset_sum _ hs,
    finsum_mem_eq_finite_toFinset_sum _ hs, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ E ?_).trans ?_
  · intro x hx
    have hx' := hs.mem_toFinset.mp hx
    convert h x hx'.1 hx'.2 using 2
    ring
  · rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hs]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
      (fun _ hx => hx.1) hm)) hE

lemma per_degree {q δ d B : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hd : d ≤ δ/3)
    (hd' : d ≤ 1/3) (hB : 0 < B) {n j : ℕ} (hj : j ≤ 101*n/200)
    (hn : 1 ≤ n) :
    (j : ℝ) * (q^j * (B * q ^ ((1-δ) * ((n-j : ℕ) : ℝ)) + n)) ≤
      (B+1) * (n:ℝ)^2 * q ^ ((1-d) * n) := by
  have hq0 := zero_lt_one.trans hq
  have hjn : j ≤ n := by omega
  have hjr : (j:ℝ) ≤ n := by exact_mod_cast hjn
  have hj3 : 3 * (j:ℝ) ≤ 2 * n := by exact_mod_cast (show 3*j ≤ 2*n by omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : q^j * q ^ ((1-δ) * ((n-j : ℕ) : ℝ)) ≤ q ^ ((1-d) * n) := by
    rw [← Real.rpow_natCast q j, ← Real.rpow_add hq0, Nat.cast_sub hjn]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (n:ℝ)),
      mul_le_mul_of_nonneg_left hj3 hδ.le]
  have h2 : q^j ≤ q ^ ((1-d) * n) := by
    rw [← Real.rpow_natCast q j]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (n:ℝ))]
  calc
    _ = (j:ℝ) * B * (q^j * q ^ ((1-δ) * ((n-j : ℕ) : ℝ))) +
        ((j:ℝ) * n) * q^j := by ring
    _ ≤ ((n:ℝ)^2 * B) * q ^ ((1-d) * n) + (n:ℝ)^2 * q ^ ((1-d) * n) := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith : (j:ℝ) ≤ (n:ℝ)^2)
          hB.le) h1 (by positivity) (by positivity))
        (mul_le_mul (by nlinarith : (j:ℝ) * n ≤ (n:ℝ)^2) h2 (by positivity) (by positivity))
    _ = _ := by ring

lemma total_short {q d B : ℝ} (hq : 1 < q) (hB : 0 < B) {n : ℕ} (hn : 1 ≤ n)
    (U V : ℕ → ℝ)
    (h : ∀ j, j ≤ 101*n/200 → |U j - V j * q^n| ≤
      (B+1) * (n:ℝ)^2 * q ^ ((1-d) * n)) :
    |(∑ j ∈ range (101*n/200+1), U j) - (∑ j ∈ range (101*n/200+1), V j) * q^n|
      ≤ (B+1) * (n:ℝ)^4 * q ^ ((1-d) * n) := by
  have hq0 := zero_lt_one.trans hq
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun j hj =>
    h j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans ?_)
  rw [card_range, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_comm _ (B+1), mul_assoc (B+1)]
  have hr : ((101*n/200+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show 101*n/200+1 ≤ n by omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [show (n:ℝ)^4 = (n:ℝ)^2 * (n:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma combine {q d a b A B C D : ℝ} (hq : 1 < q) (ha : d ≤ a) (hb : d ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    {n : ℕ} (hn : 1 ≤ n) (U : ℕ → ℝ) (V S : ℝ)
    (hshort : |(∑ j ∈ range (101*n/200+1), U j) - V * q^n| ≤
      (B+1) * (n:ℝ)^4 * q ^ ((1-d) * n))
    (hlong : |∑ j ∈ Ioc (101*n/200) n, U j| ≤ C * (n:ℝ)^4 * q ^ ((1-a) * n))
    (hmain : |V + S| ≤ A * q ^ (-b * n))
    (hD : (n:ℝ)^4 * q ^ ((1-d) * n) ≤ D * q ^ ((1-d/2) * n)) :
    |-(∑ j ∈ range (n+1), U j) - S * q^n| ≤
      ((B+1+C+A)*D) * q ^ ((1-d/2) * n) := by
  have hq0 := zero_lt_one.trans hq
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : |∑ j ∈ Ioc (101*n/200) n, U j| ≤ C * (n:ℝ)^4 * q ^ ((1-d) * n) :=
    hlong.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (by positivity))) (by positivity))
  have hm : |(V+S)*q^n| ≤ A * (n:ℝ)^4 * q ^ ((1-d) * n) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < q^n)]
    refine (mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ q^n)).trans ?_
    rw [mul_assoc, ← Real.rpow_natCast q n, ← Real.rpow_add hq0]
    exact mul_le_mul (le_mul_of_one_le_right hA.le (one_le_pow₀ hn1))
      (Real.rpow_le_rpow_of_exponent_le hq.le (by
        nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (n:ℝ))]))
      (by positivity) (by positivity)
  have hs := sum_range_add_sum_Ico U (show 101*n/200+1 ≤ n+1 by omega)
  rw [Ico_add_one_add_one_eq_Ioc] at hs
  rw [← hs, show -( (∑ j ∈ range (101*n/200+1), U j) +
        ∑ j ∈ Ioc (101*n/200) n, U j) - S * q^n =
      -(((∑ j ∈ range (101*n/200+1), U j) - V*q^n) +
        (∑ j ∈ Ioc (101*n/200) n, U j) + (V+S)*q^n) by ring, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hshort hl)) hm).trans ?_)
  convert mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ B+1+C+A) using 1 <;> ring

end WeightedPair
end
open WeightedPair
set_option maxHeartbeats 2400000 in

theorem Conjectures.Goldbach.TgfqtWeighted : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(∑ᶠ f : Polynomial K, if M n f then L f * L (f + h) else 0) - S h * q^n| ≤ B * q ^ ((1-c) * n)) := by
  classical
  intro K _ _ q M L factor S p _ hp ho hq
  have hq1 : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := K))
  have hq0 := zero_lt_one.trans hq1
  let δ := Real.logb q (Real.sqrt q / (600 * Real.exp 1 * p)) / 2
  have hp' : 0 < p := hp.pos
  have hδ : 0 < δ := by
    apply half_pos
    apply Real.logb_pos hq1
    exact (one_lt_div (by positivity)).mpr (Real.lt_sqrt_of_sq_lt hq)
  obtain ⟨B,hB,hshort⟩ := Conjectures.Goldbach.TgfqtShort K p hp ho hq
  obtain ⟨a,C,ha,hC,hlong⟩ := Conjectures.Goldbach.TgfqtLong K p hp ho hq
  obtain ⟨b,A,hb,hA,hmain⟩ := Conjectures.Goldbach.TgfqtMainTerm K p hp ho hq
  let d := min (min (δ/3) (1/3)) (min a b)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨D,hD,habs⟩ := absorb hq1 hd 4
  refine ⟨d/2,(B+1+C+A)*D, by positivity, by positivity, ?_⟩
  intro n h hh hn
  have hn1 : 1 ≤ n := by omega
  let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard
    {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
  let phi := fun (g : Polynomial K) =>
    (Set.ncard {x : Polynomial K | x.degree < g.degree ∧ IsCoprime x g} : ℝ)
  let F := fun (j : ℕ) (C : Polynomial K) =>
    ∑ᶠ u : Polynomial K, if M (n-j) u ∧ IsCoprime u h then L (h+C*u) else 0
  let U := fun (j : ℕ) => (j:ℝ) *
    ∑ᶠ g : Polynomial K, if M j g ∧ IsCoprime g h then mu g * F j g else 0
  let V := fun (j : ℕ) => (j:ℝ) *
    ∑ᶠ g : Polynomial K, if M j g ∧ IsCoprime g h then mu g / phi g else 0
  have fin (i : ℕ) : {f | M i f}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [Conjectures.Goldbach.TgfqtMonics K i]
    positivity
  rw [Conjectures.Goldbach.TgfqtSplit K n h hh hn]
  refine combine hq1 (d := d) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hA hB hC hn1 U
    (∑ j ∈ Finset.range (101*n/200+1), V j) (S h) ?_ (hlong n h hh hn)
    (hmain n h hh hn) (habs n)
  apply total_short hq1 hB hn1 U V
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    simp only [U,V,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    positivity
  have hjn : j ≤ n := by omega
  let T := B * q ^ ((1-δ) * ((n-j : ℕ) : ℝ))
  have hw := weight_error (M j) (fun g => IsCoprime g h) mu (F j) phi
    (q^n) (T + n) (fin j) (by unfold T; positivity)
  have hc : ({g | M j g}.ncard : ℝ) = q^j := by
    rw [Conjectures.Goldbach.TgfqtMonics K j]
    exact Nat.cast_pow _ _
  unfold U V
  rw [mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast]
  refine le_trans ?_ (per_degree hq1 hδ (d := d)
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) hB hj hn1)
  rw [← hc]
  refine mul_le_mul_of_nonneg_left (hw ?_) (by positivity)
  intro g hg hgh
  by_cases hs : Squarefree g
  · have hm : |mu g| = 1 := by
      simp only [mu, ite_eq_left hs, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_mul,hm,one_mul]
    apply restrict_error (M (n-j)) (fun u => IsCoprime u h)
      (fun f => M n f ∧ g ∣ f-h) (fun u => L (h+g*u)) L
      (fun u => h+g*u) (fin (n-j))
      (Conjectures.Goldbach.TgfqtProgression K n h hh hn j g hjn hg)
      _ (fun _ => rfl) (Conjectures.Goldbach.TgfqtDrop K n h hh hn j g hjn hg hgh)
      (hshort n j g h (by omega) hj hg hs hgh.symm)
    intro x
    exact finsum_nonneg fun P => by split <;> positivity
  · simp only [mu, ite_eq_right hs, zero_mul, abs_zero]
    unfold T
    positivity
