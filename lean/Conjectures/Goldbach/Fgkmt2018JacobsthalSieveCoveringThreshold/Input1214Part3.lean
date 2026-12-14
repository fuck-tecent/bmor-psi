import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1214Part2

namespace FgkmtInput1214
noncomputable section
namespace OMA_FGKMT_H4
open Finset Real MeasureTheory
open Filter (Tendsto atTop eventually_ge_atTop)
open scoped BigOperators Classical
open Nat (Coprime totient_mul totient_prime totient_pos totient_one totient_le coprime_prod_left_iff coprime_prod_right_iff coprime_primes mul_div_cancel' div_pos div_dvd_of_dvd div_dvd_div floor_le le_floor mem_divisors mem_primesLE mem_primeFactors cast_prod cast_sub cast_one cast_zero cast_mul sub_le lcm_pos prime_two zero_le mod_lt)
open Fintype (card_coe card_prod mem_piFinset)
open Real (log_two_lt_d9 log_two_gt_d9 volume_Ioo norm_eq_abs)
lemma ἤ {W : ℕ} (a : Squarefree W) :
    Nonempty (Φ W ≃+* (∀ s : W.primeFactors, Φ s.1)) := by
  obtain ⟨e⟩ := ŗ W.primeFactors id λ s d t c b ↦
    (coprime_primes (ϱ d) (ϱ c)).mpr b
  exact ⟨(ZMod.ringEquivCongr (ϵ a).symm).trans e⟩
lemma ἕ {ι : Type*} [ć ι] (s : Ξ ι) (m : ι → ℕ)
    (b : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (m i) (m j)) (a : ι → ℤ) :
    ∃ c : Φ (∏ i ∈ s, m i), ∀ n : ℤ,
      (n : Φ (∏ i ∈ s, m i)) = c ↔ ∀ i ∈ s, (m i : ℤ) ∣ n - a i := by
  obtain ⟨e⟩ := ŗ s m b
  refine ⟨e.symm (λ i ↦ (a i.1 : Φ (m i.1))), λ n ↦ ?_⟩
  rw [← e.injective.eq_iff, e.apply_symm_apply, funext_iff]
  simp only [map_intCast, Pi.intCast_apply, Subtype.forall]
  exact forall₂_congr λ i _ ↦ by rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
lemma ž {ι : Type*} [ć ι] (s : Ξ ι) (m : ι → ℕ)
    (a : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (m i) (m j)) (u : ∀ i, (Φ (m i))ˣ) :
    ∃ U : (Φ (∏ i ∈ s, m i))ˣ, ∀ p : ℕ,
      (p : Φ (∏ i ∈ s, m i)) = (U : Φ (∏ i ∈ s, m i)) ↔
        ∀ i ∈ s, (p : Φ (m i)) = (u i : Φ (m i)) := by
  obtain ⟨e⟩ := ŗ s m a
  let U := Units.map e.symm.toRingHom.toMonoidHom
    ⟨λ i : s ↦ (u i.1 : Φ (m i.1)), λ i ↦ (↑(u i.1)⁻¹ : Φ (m i.1)),
      funext λ i ↦ Units.mul_inv _, funext λ i ↦ Units.inv_mul _⟩
  refine ⟨U, λ p ↦ ?_⟩
  have b : e (U : Φ (∏ i ∈ s, m i)) = λ i : ↥s ↦ (u i.1 : Φ (m i.1)) := e.apply_symm_apply _
  rw [← e.injective.eq_iff, b, funext_iff]; simp only [map_natCast, Pi.natCast_apply, Subtype.forall]
lemma ἠ {r W p : ℕ} [NeZero W] (d : Squarefree W)
    (c : ∀ s ∈ W.primeFactors, ¬ s ∣ p) (h : Ψ r → ℕ) :
    ((univ : Ξ (Φ W)).filter (λ a ↦ ∀ i : Ψ r, IsUnit (a + (h i : Φ W) * p))).card =
      ∏ s ∈ W.primeFactors, (s - (univ.image (λ i : Ψ r ↦ (h i : Φ s))).card) := by
  have : ∀ s : W.primeFactors, NeZero s.1 := λ s ↦ ⟨(ϱ s.2).ne_zero⟩
  obtain ⟨e⟩ := ἤ d
  let j : ∀ s : W.primeFactors, Ξ (Φ s.1) :=
    λ s ↦ univ.filter (λ a ↦ ∀ i : Ψ r, IsUnit (a + (h i : Φ s.1) * p))
  have f : ∀ a : Φ W, (∀ i, IsUnit (a + (h i : Φ W) * p)) ↔ e a ∈ Æ j := λ a ↦ by
    simp only [ě, j, đ, ß, ĵ]
    exact ⟨λ g s i ↦ by simpa using (g i).map (RingHom.comp (Pi.evalRingHom _ s) e.toRingHom),
      λ g i ↦ by simpa using (Pi.isUnit_iff.mpr λ s ↦ by simpa using g s i : IsUnit (e (a + (h i : Φ W) * p))).map e.symm.toRingHom⟩
  rw [card_bij (λ a _ ↦ e a) (λ a g ↦ (f a).mp (Ë g).2) (λ _ _ _ _ h ↦ e.injective h)
      (λ b q ↦ ⟨e.symm b, Ì ⟨ß _, (f _).mpr (by simpa using q)⟩, e.apply_symm_apply b⟩),
    Fintype.card_piFinset, univ_eq_attach, ← prod_attach W.primeFactors]
  refine â rfl λ s _ ↦ ?_
  have : Fact s.1.Prime := ⟨ϱ s.2⟩
  have m : (p : Φ s.1) ≠ 0 := λ o ↦ c s.1 s.2 ((ZMod.natCast_eq_zero_iff p s.1).mp o)
  let k := (univ.image (λ i : Ψ r ↦ (h i : Φ s.1))).image (λ x ↦ -(x * (p : Φ s.1)))
  have l : j s = univ \ k := by
    ext a; simp only [j, k, đ, ß, ĵ, mem_sdiff, mem_image, isUnit_iff_ne_zero, not_exists, not_and]
    exact ⟨λ g x ⟨i, hxi⟩ hax ↦ g i (by rw [← hax, ← hxi, neg_add_cancel]),
      λ g i o ↦ g (h i) ⟨i, rfl⟩ (eq_neg_of_add_eq_zero_left o).symm⟩
  rw [l, card_sdiff_of_subset (subset_univ _), Ě, ZMod.card,
    card_image_of_injective _ λ _ _ n ↦ mul_right_cancel₀ m (neg_inj.mp n)]
lemma ἡ {r W q : ℕ} [NeZero W] (d : Squarefree W)
    (c : ∀ s ∈ W.primeFactors, ¬ s ∣ q) (h : Ψ r → ℕ) (a : Ψ r) :
    ((univ : Ξ ((Φ W)ˣ)).filter (λ u : (Φ W)ˣ ↦ ∀ i : Ψ r, IsUnit ((q : Φ W) + ((h i : Φ W) - h a) * (u : Φ W)))).card =
      ∏ s ∈ W.primeFactors, (s - (univ.image (λ i : Ψ r ↦ (h i : Φ s))).card) := by
  have : ∀ s : W.primeFactors, NeZero s.1 := λ s ↦ ⟨(ϱ s.2).ne_zero⟩
  obtain ⟨e⟩ := ἤ d
  let α : (Φ W)ˣ ≃* (∀ s : W.primeFactors, (Φ s.1)ˣ) := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  let p : ∀ s : W.primeFactors, Ξ ((Φ s.1)ˣ) :=
    λ s ↦ univ.filter (λ u : (Φ s.1)ˣ ↦ ∀ i : Ψ r, IsUnit ((q : Φ s.1) + ((h i : Φ s.1) - h a) * (u : Φ s.1)))
  have j : ∀ u : (Φ W)ˣ, (∀ i, IsUnit ((q : Φ W) + ((h i : Φ W) - h a) * (u : Φ W))) ↔ α u ∈ Æ p := λ u ↦ by
    simp only [ě, p, đ, ß, ĵ]
    exact ⟨λ l s i ↦ by simpa [α] using (l i).map (RingHom.comp (Pi.evalRingHom _ s) e.toRingHom),
      λ l i ↦ by simpa using (Pi.isUnit_iff.mpr λ s ↦ by simpa [α] using l s i : IsUnit (e ((q : Φ W) + (h i - h a) * u))).map e.symm.toRingHom⟩
  rw [card_bij (λ u _ ↦ α u) (λ u l ↦ (j u).mp (Ë l).2) (λ _ _ _ _ h ↦ α.injective h)
      (λ b ι ↦ ⟨α.symm b, Ì ⟨ß _, (j _).mpr (by simpa using ι)⟩, α.apply_symm_apply b⟩),
    Fintype.card_piFinset, univ_eq_attach, ← prod_attach W.primeFactors]
  refine â rfl λ s _ ↦ ?_
  have : Fact s.1.Prime := ⟨ϱ s.2⟩
  have v : (q : Φ s.1) ≠ 0 := λ δ ↦ c s.1 s.2 ((ZMod.natCast_eq_zero_iff q s.1).mp δ)
  let k := univ.image (λ i : Ψ r ↦ (h i : Φ s.1))
  let β := k.erase (h a : Φ s.1)
  have o : 1 ≤ k.card := card_pos.mpr ⟨_, mem_image_of_mem _ (ß a)⟩
  let f : Φ s.1 → Φ s.1 := λ x ↦ -(q : Φ s.1) * (x - (h a : Φ s.1))⁻¹
  let m : Ξ ((Φ s.1)ˣ) := univ.filter (λ u ↦ (u : Φ s.1) ∈ β.image f)
  have γ : p s = univ \ m := by
    ext u; simp only [p, m, β, k, đ, ß, ĵ, mem_sdiff, mem_image, mem_erase, isUnit_iff_ne_zero, not_exists, not_and]
    constructor
    · intro l x ⟨n, i, ε⟩ θ
      apply l i; rw [← θ, ε]; dsimp only [f]
      rw [mul_comm (x - (h a : Φ s.1)), Ĩ, inv_mul_cancel₀ (sub_ne_zero.mpr n), Ğ, add_neg_cancel]
    · intro l i δ
      have n : (h i : Φ s.1) ≠ (h a : Φ s.1) := λ w ↦ v (by simpa [w] using δ)
      have t := sub_ne_zero.mpr n
      refine l (h i) ⟨n, i, rfl⟩ (Eq.symm (mul_left_cancel₀ t ?_))
      dsimp only [f]; rw [mul_comm (-(q : Φ s.1)), ← Ĩ, mul_inv_cancel₀ t, ĝ]
      exact eq_neg_of_add_eq_zero_right δ
  have g : m.card = β.card :=
    (card_bij (λ (u : (Φ s.1)ˣ) _ ↦ (u : Φ s.1)) (λ _ l ↦ (Ë l).2) (λ _ _ _ _ h ↦ Units.ext h)
      λ y ζ ↦ by
        obtain ⟨x, η, rfl⟩ := mem_image.mp ζ
        exact ⟨Units.mk0 _ (mul_ne_zero (neg_ne_zero.mpr v) (inv_ne_zero (sub_ne_zero.mpr (Ñ η).1))), Ì ⟨ß _, ζ⟩, rfl⟩).trans
      (card_image_of_injOn λ _ _ _ _ w ↦ sub_left_inj.mp (inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr v) w)))
  rw [γ, card_sdiff_of_subset (subset_univ _), Ě, ZMod.card_units_eq_totient,
    totient_prime (ϱ s.2), g, card_erase_of_mem (mem_image_of_mem _ (ß a))]
  have z : k.card ≤ s.1 := by simpa [ZMod.card] using card_le_univ k
  dsimp only [k] at o z ⊢; omega
def ł {r : ℕ} (h : Ψ r → ℕ) (T : Ξ ℤ) (W : ℕ)
    (D : Ξ (Ψ r → ℕ)) (lam : (Ψ r → ℕ) → ℝ) (p : ℕ) (n : ℤ) : ℝ :=
  if n ∈ T ∧ ∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W) then
    (∑ d ∈ D.filter (λ d ↦ ∀ i : Ψ r, (d i : ℤ) ∣ n + (h i : ℤ) * p), lam d) ^ 2
  else 0
lemma ő {r K t R p : ℕ}
    (a : ∀ s : ℕ, s.Prime → s ≤ t → s ∣ K)
    (u : 2 * r ^ 2 ≤ t) (v : p.Prime) (w : R < p)
    (h : Ψ r → ℕ) (c : Function.Injective h) (b : ∀ i, h i ≤ 2 * r ^ 2)
    {d e : Ψ r → ℕ} (g : (∏ i, d i).Coprime K) (l : ∏ i, d i ≤ R) (f : ∀ i, 1 ≤ d i)
    {i j : Ψ r} (m : i ≠ j) {n : ℤ}
    (q : (d i : ℤ) ∣ n + (h i : ℤ) * p) (o : (e j : ℤ) ∣ n + (h j : ℤ) * p) :
    Coprime (d i) (e j) := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨s, y, β⟩ := Nat.exists_prime_and_dvd hne
  have x := β.trans (Ä _ _)
  have γ : s ≤ R := (Â (prod_pos λ k _ ↦ f k) (x.trans (à d (ß i)))).trans l
  have δ : t < s := by
    by_contra hle; exact y.not_dvd_one (g.gcd_eq_one ▸ ς (x.trans (à d (ß i))) (a s y (not_lt.mp hle)))
  have z : (s : ℤ) ∣ ((h i : ℤ) - h j) * p := by
    simpa [sub_mul, add_sub_add_left_eq_sub] using dvd_sub ((Int.natCast_dvd_natCast.mpr x).trans q) ((Int.natCast_dvd_natCast.mpr (β.trans (Å _ _))).trans o)
  have α : s ∣ ((h i : ℤ) - h j).natAbs * p := by have := Int.natCast_dvd.mp z; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  rcases y.dvd_mul.mp α with h1 | h2
  · have := Â (ϰ λ ε ↦ m (c (by omega))) h1; have := b i; have := b j; omega
  · have := (v.eq_one_or_self_of_dvd s h2).resolve_left y.ne_one; omega
lemma Ř {r K R W : ℕ} (g : W ∣ K)
    {d e : Ψ r → ℕ}
    (b : (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    (a : (∀ i, 1 ≤ e i) ∧ Squarefree (∏ i, e i) ∧ (∏ i, e i).Coprime K ∧ ∏ i, e i ≤ R)
    (c : ∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) :
    let m : Ψ r → ℕ := λ i ↦ Nat.lcm (d i) (e i)
    let Q := ∏ i, m i
    (∀ i j, i ≠ j → Coprime (m i) (m j)) ∧ 1 ≤ Q ∧ Q ≤ R ^ 2 ∧
      Squarefree Q ∧ Q.Coprime K ∧ W.Coprime Q := by
  intro m Q
  have o : ∀ {f : Ψ r → ℕ}, Squarefree (∏ i, f i) → ∀ i j, i ≠ j → Coprime (f i) (f j) := λ {f} γ i j l ↦
    (ϕ (γ.squarefree_of_dvd (by have := ú {i, j} univ f (subset_univ _); rwa [prod_pair l] at this))).1
  have h : ∀ i j, i ≠ j → Coprime (m i) (m j) := λ i j l ↦
    ((((o b.2.1 i j l).mul_right (c i j l)).coprime_dvd_right (Ã _ _)).mul_left
      (((c j i l.symm).symm.mul_right (o a.2.1 i j l)).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)
  have p : 1 ≤ Q := prod_pos λ i _ ↦ lcm_pos (b.1 i) (a.1 i)
  have x : Q ≤ R ^ 2 :=
    (prod_le_prod λ i _ ↦ Â (Nat.mul_pos (b.1 i) (a.1 i)) (Ã _ _)).trans
      ((prod_mul_distrib.trans_le (Nat.mul_le_mul b.2.2.2 a.2.2.2)).trans_eq (sq R).symm)
  have k : Q.Coprime K := û λ i _ ↦
    ((b.2.2.1.coprime_dvd_left (à d (ß i))).mul_left
      (a.2.2.1.coprime_dvd_left (à e (ß i)))).coprime_dvd_left (Ã _ _)
  have w : Squarefree Q := by
    have y : ∀ i, Squarefree (m i) := λ i ↦ by
      have ι := b.2.1.squarefree_of_dvd (à d (ß i))
      have θ := a.2.1.squarefree_of_dvd (à e (ß i))
      rw [Ĺ]; intro s q ε
      have v : d i ≠ 0 := by have := b.1 i; omega
      have u : e i ≠ 0 := by have := a.1 i; omega
      have α := (q.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero v u)).mp (by rwa [sq])
      have γ : (m i).factorization s = max ((d i).factorization s) ((e i).factorization s) := by dsimp only [m]; rw [Nat.factorization_lcm v u]; rfl
      have δ : ∀ {n : ℕ}, n ≠ 0 → Squarefree n → n.factorization s ≤ 1 := λ ζ β ↦ by
        by_contra hgt; exact q.not_isUnit (β s (by rw [← sq]; exact (q.pow_dvd_iff_le_factorization ζ).mpr (by omega)))
      have := δ v ι; have := δ u θ; rw [γ] at α; omega
    have z : ∀ s : Ξ (Ψ r), Squarefree (∏ i ∈ s, m i) := λ s ↦ by
      induction s using È with
      | empty => simp
      | @insert i t hi ih =>
        rw [prod_insert hi, ĺ]
        exact ⟨ü λ j η ↦ h i j (λ e ↦ hi (e ▸ η)), y i, ih⟩
    exact z univ
  exact ⟨h, p, x, w, k, (k.coprime_dvd_right g).symm⟩
lemma Ű {α : Type*} {r : ℕ} (S : Ξ α) (P : α → Prop)
    (f : α → Ψ r → ℤ) (g : Ξ (Ψ r → ℕ)) (c : (Ψ r → ℕ) → ℝ) :
    ∑ x ∈ S, (if P x then (∑ d ∈ g.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ f x i), c d) ^ 2 else 0) =
      ∑ d ∈ g, ∑ e ∈ g, c d * c e *
        ((S.filter (λ x ↦ P x ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ f x i)).card : ℝ) := by
  have h : ∀ (a b : ℕ) (z : ℤ), ((Nat.lcm a b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := λ a b z ↦ by
    rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
  have j : ∀ x ∈ S, (if P x then (∑ d ∈ g.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ f x i), c d) ^ 2 else 0) =
      ∑ d ∈ g, ∑ e ∈ g, if P x ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ f x i then c d * c e else 0 := λ x _ ↦ by
    by_cases hP : P x
    · rw [ite_eq_left hP, sq, Ĕ, ē]
      refine á rfl λ d _ ↦ by
        rw [Ē]; refine á rfl λ e _ ↦ ?_
        simp only [hP, ĵ, h, forall_and]
        by_cases hd : ∀ i, (d i : ℤ) ∣ f x i <;> by_cases he : ∀ i, (e i : ℤ) ∣ f x i <;> simp [hd, he]
    · simp [hP]
  rw [á rfl j, Ĳ]
  refine á rfl λ d _ ↦ by
    rw [Ĳ]; exact á rfl λ e _ ↦ by rw [← Ĕ, ĥ, Ĝ, ĩ]
lemma Ἒ {r : ℕ} (D : Ξ (Ψ r → ℕ))
    (c : ∀ d ∈ D, Squarefree (∏ i, d i)) (Q : ℕ) (e : Squarefree Q) :
    ((D ×ˢ D).filter (λ de ↦
        (∀ i j : Ψ r, i ≠ j → Coprime (de.1 i) (de.2 j)) ∧
        (∏ i : Ψ r, Nat.lcm (de.1 i) (de.2 i)) = Q)).card ≤ (3 * r) ^ Q.primeFactors.card := by
  set F := (D ×ˢ D).filter (λ de ↦
    (∀ i j : Ψ r, i ≠ j → Coprime (de.1 i) (de.2 j)) ∧ (∏ i : Ψ r, Nat.lcm (de.1 i) (de.2 i)) = Q)
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases F.eq_empty_or_nonempty with hemp | ⟨de, g⟩
    · simp [hemp]
    · have ρ : Q = 1 := by simpa using (Ë g).2.2.symm
      subst ρ
      simpa using card_le_one.mpr λ a _ b _ ↦ Prod.ext (funext λ i ↦ Fin.elim0 i) (funext λ i ↦ Fin.elim0 i)
  have x : ∀ de ∈ F, ∀ s ∈ Q.primeFactors, ∃ i : Ψ r, s ∣ Nat.lcm (de.1 i) (de.2 i) := λ de g s p ↦ by
    obtain ⟨i, _, n⟩ := (Prime.dvd_finsetProd_iff (ϱ p).prime _).mp
      ((Ë g).2.2.symm ▸ ϖ p)
    exact ⟨i, n⟩
  have t : ∀ de ∈ F, ∀ s ∈ Q.primeFactors, ∀ i j,
      s ∣ Nat.lcm (de.1 i) (de.2 i) → s ∣ Nat.lcm (de.1 j) (de.2 j) → i = j := λ de g s p i j n ψ ↦ by
    obtain ⟨w, β, _⟩ := Ë g; obtain ⟨A, ω⟩ := Ï w
    by_contra hne
    have q : ∀ {f : Ψ r → ℕ}, Squarefree (∏ k, f k) → Coprime (f i) (f j) := λ {f} hf ↦
      (ϕ (hf.squarefree_of_dvd (by have := ú {i, j} univ f (subset_univ _); rwa [prod_pair hne] at this))).1
    have γ : Coprime (Nat.lcm (de.1 i) (de.2 i)) (Nat.lcm (de.1 j) (de.2 j)) :=
      ((((q (c _ A)).mul_right (β i j hne)).coprime_dvd_right (Ã _ _)).mul_left
        ((((β j i (Ne.symm hne)).symm).mul_right (q (c _ ω))).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)
    exact (ϱ p).not_dvd_one (γ.gcd_eq_one ▸ ς n ψ)
  let φ := {b : Bool × Bool // b ≠ (false, false)}
  have σ : Fintype.card φ = 3 := by decide
  let l : (Ψ r → ℕ) × (Ψ r → ℕ) → (Q.primeFactors → φ × Ψ r) := λ de s ↦
    if hmem : de ∈ F then
      let i := Classical.choose (x de hmem s.1 s.2)
      let b : Bool × Bool := (decide (s.1 ∣ de.1 i), decide (s.1 ∣ de.2 i))
      have δ : b ≠ (false, false) := λ υ ↦ by
        rcases (ϱ s.2).dvd_mul.mp ((Classical.choose_spec (x de hmem s.1 s.2)).trans (Ã _ _)) with ε | hb'
        · exact (by simpa [b] using Ć Prod.fst υ : ¬ s.1 ∣ de.1 i) ε
        · exact (by simpa [b] using Ć Prod.snd υ : ¬ s.1 ∣ de.2 i) hb'
      (⟨b, δ⟩, i)
    else (⟨(true, true), by decide⟩, ⟨0, ϰ hr0⟩)
  have z : ĉ l (F : Set _) := λ a ε b δ α ↦ by
    have o : ∀ de (g : de ∈ F) (i : Ψ r) (s : ℕ),
        (s ∈ (de.1 i).primeFactors ↔ ∃ p : s ∈ Q.primeFactors, (l de ⟨s, p⟩).2 = i ∧ (l de ⟨s, p⟩).1.1.1 = true) ∧
        (s ∈ (de.2 i).primeFactors ↔ ∃ p : s ∈ Q.primeFactors, (l de ⟨s, p⟩).2 = i ∧ (l de ⟨s, p⟩).1.1.2 = true) := λ de g i s ↦ by
      obtain ⟨w, _, ζ⟩ := Ë g; obtain ⟨θ, η⟩ := Ï w
      have y : ∀ {u : ℕ}, u ∣ Nat.lcm (de.1 i) (de.2 i) → s ∈ u.primeFactors →
          ∃ p : s ∈ Q.primeFactors, (l de ⟨s, p⟩).2 = i ∧ s ∣ u := λ χ v ↦ by
        have τ := (ϖ v).trans χ
        have m : s ∈ Q.primeFactors := mem_primeFactors.mpr ⟨ϱ v, ζ ▸ τ.trans (à _ (ß i)), e.ne_zero⟩
        exact ⟨m, by simp [l, g, t de g s m _ i (Classical.choose_spec (x de g s m)) τ], ϖ v⟩
      refine ⟨⟨λ h ↦ let ⟨m, n, hd⟩ := y (Nat.dvd_lcm_left _ _) h; ⟨m, n, by simp [l, g] at n ⊢; rw [n]; exact hd⟩,
        λ ⟨m, n, ht⟩ ↦ by simp only [l, g, ↓reduceDIte, decide_eq_true_eq] at n ht; rw [n] at ht; exact mem_primeFactors.mpr ⟨ϱ m, ht, ((c _ θ).squarefree_of_dvd (à de.1 (ß i))).ne_zero⟩⟩,
        ⟨λ h ↦ let ⟨m, n, hd⟩ := y (Nat.dvd_lcm_right _ _) h; ⟨m, n, by simp [l, g] at n ⊢; rw [n]; exact hd⟩,
        λ ⟨m, n, ht⟩ ↦ by simp only [l, g, ↓reduceDIte, decide_eq_true_eq] at n ht; rw [n] at ht; exact mem_primeFactors.mpr ⟨ϱ m, ht, ((c _ η).squarefree_of_dvd (à de.2 (ß i))).ne_zero⟩⟩⟩
    obtain ⟨ξ, ν⟩ := Ï (Ë ε).1
    obtain ⟨κ, ι⟩ := Ï (Ë δ).1
    refine Prod.ext (funext λ i ↦ ?_) (funext λ i ↦ ?_)
    · rw [← ϵ ((c _ ξ).squarefree_of_dvd (à a.1 (ß i))),
        ← ϵ ((c _ κ).squarefree_of_dvd (à b.1 (ß i)))]
      congr 1; ext s; rw [(o a ε i s).1, (o b δ i s).1, α]
    · rw [← ϵ ((c _ ν).squarefree_of_dvd (à a.2 (ß i))),
        ← ϵ ((c _ ι).squarefree_of_dvd (à b.2 (ß i)))]
      congr 1; ext s; rw [(o a ε i s).2, (o b δ i s).2, α]
  simpa [Fintype.card_pi, card_prod, Ç, σ] using card_le_card_of_injOn l (λ _ _ ↦ mem_coe.mpr (ß _)) z
lemma ſ {K d R r : ℕ} (c : ∀ s : ℕ, s.Prime → s ≤ d → s ∣ K) :
    ∑ Q ∈ (Icc 1 (R ^ 2)).filter (λ Q ↦ Squarefree Q ∧ Q.Coprime K),
        ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) ≤
      exp (18 * (r : ℝ) ^ 2 * ∑ p ∈ ϑ (R ^ 2) \ ϑ d, (1 : ℝ) / p) := by
  set γ := (Icc 1 (R ^ 2)).filter (λ Q ↦ Squarefree Q ∧ Q.Coprime K)
  set P := ϑ (R ^ 2) \ ϑ d
  have n : ∀ s : Ξ ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := λ s ↦ by
    induction s using È with
    | empty => intro _; simp
    | @insert p t hpt ih =>
      intro k; have g := k p (Ù _ _)
      rw [prod_insert hpt, totient_mul (ü λ q x ↦
        (coprime_primes g (k q (Ø x))).mpr λ e ↦ hpt (e ▸ x)),
        totient_prime g, prod_insert hpt, ih λ q x ↦ k q (Ø x)]
  have j : ∀ Q ∈ γ, ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) =
      ∏ p ∈ Q.primeFactors, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) := λ Q β ↦ by
    have δ : (Q.totient : ℝ) = ∏ p ∈ Q.primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [← ϵ (Ë β).2.1, n _ λ p g ↦ ϱ g]
      rw [Ė]; exact â rfl λ p g ↦ by rw [cast_sub (ϱ g).one_le, Ę]
    rw [δ, Ĭ, ģ]
  have v : ĉ Nat.primeFactors (γ : Set ℕ) := λ a θ b η z ↦ by
    rw [← ϵ (Ë θ).2.1, ← ϵ (Ë η).2.1, z]
  have o : γ.image Nat.primeFactors ⊆ P.powerset := λ S α ↦ by
    obtain ⟨Q, β, rfl⟩ := mem_image.mp α; obtain ⟨w, _, m⟩ := Ë β
    refine Ô λ p g ↦ ?_
    have l := ϱ g; have u := ϖ g
    have ζ : d < p := by by_contra hle; exact l.not_dvd_one (m.gcd_eq_one ▸ ς u (c p l (not_lt.mp hle)))
    exact mem_sdiff.mpr ⟨Ö ⟨(Â (Í w).1 u).trans (Í w).2, l⟩, λ h ↦ by have := (Õ h).1; omega⟩
  rw [á rfl j, ← sum_image (f := λ S : Ξ ℕ ↦ ∏ p ∈ S, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1))) v]
  refine (Ú o λ S α _ ↦ æ λ p g ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (mem_sdiff.mp (Ó α g)).1).2.two_le
    exact ã (by positivity) (by linarith)).trans ((prod_one_add _).symm.trans_le ?_)
  rw [Ē, exp_sum]
  refine è (λ p g ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (mem_sdiff.mp g).1).2.two_le
    have : 0 ≤ 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1) := ã (by positivity) (by linarith); linarith) λ p g ↦ by
    have ε : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (mem_sdiff.mp g).1).2.two_le
    have y : 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1) ≤ 18 * (r : ℝ) ^ 2 * ((1 : ℝ) / p) := by
      rw [mul_one_div, ô (by linarith) (by linarith)]; nlinarith [í (r : ℝ)]
    linarith [ó (18 * (r : ℝ) ^ 2 * ((1 : ℝ) / p))]
lemma ű {x m : ℕ} (e : 4 ≤ x) (d : 1 ≤ m) (c : m ≤ x) (a : (Φ m)ˣ) :
    let P := (Ioc (x / 2) x).filter Nat.Prime
    |(((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) -
      (P.card : ℝ) / m.totient| ≤ 2 * (x : ℝ) / m.totient := by
  intro P
  have f : (0 : ℝ) < m.totient := by exact_mod_cast ă (by omega)
  have g : (m.totient : ℝ) ≤ m := by exact_mod_cast totient_le m
  have u : (1 : ℝ) ≤ (x : ℝ) / m.totient := (one_le_div f).mpr (g.trans (by exact_mod_cast c))
  have t : (((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) ≤ 2 * (x : ℝ) / m.totient := by
    have k : ((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card ≤
        ((Icc ((x / 2 + 1 : ℕ) : ℤ) x).filter (λ n : ℤ ↦ (n : Φ m) = a)).card :=
      card_le_card_of_injOn (λ p : ℕ ↦ (p : ℤ)) (λ p o ↦ by simp only [mem_coe, đ, mem_Ioc, ġ] at o ⊢; exact ⟨⟨by omega, by omega⟩, by simpa using o.2.2⟩) (λ _ _ _ _ h ↦ Int.ofNat.inj h)
    have q := (abs_le.mp (ũ (a := ((x / 2 + 1 : ℕ) : ℤ)) (b := x) (by omega) d (a : Φ m))).2
    have j : (((x : ℤ) - ((x / 2 + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ x := by exact_mod_cast (by omega : (x : ℤ) - ((x / 2 + 1 : ℕ) : ℤ) + 1 ≤ x)
    have l : (((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) ≤
        (((Icc ((x / 2 + 1 : ℕ) : ℤ) x).filter (λ n : ℤ ↦ (n : Φ m) = a)).card : ℝ) := by exact_mod_cast k
    linarith [Ý j (by positivity : (0 : ℝ) ≤ m), Þ (Á x) f g,
      show 2 * (x : ℝ) / m.totient = (x : ℝ) / m.totient + (x : ℝ) / m.totient by ring]
  have s : (P.card : ℝ) / m.totient ≤ 2 * (x : ℝ) / m.totient := by
    have r : (P.card : ℝ) ≤ x := by exact_mod_cast (card_filter_le (Ioc (x / 2) x) Nat.Prime).trans (by rw [Nat.card_Ioc]; omega : (Ioc (x / 2) x).card ≤ x)
    linarith [Ý r f.le, show (0 : ℝ) ≤ (x : ℝ) / m.totient by positivity, show 2 * (x : ℝ) / m.totient = (x : ℝ) / m.totient + (x : ℝ) / m.totient by ring]
  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card,
    ã (Nat.cast_nonneg (α := ℝ) P.card) f.le]
lemma ἀ {r K ι R W B x f : ℕ}
    (v : Squarefree W) (t : W ∣ K) (β : B ∣ K) (δ : Coprime W B)
    (o : ∀ s : ℕ, s.Prime → s ≤ ι → s ∣ K)
    (η : 2 * r ^ 2 ≤ ι) (ρ : 1 ≤ R) (κ : R < x / 2) (σ : ι < x / 2)
    (α : ∀ s ∈ W.primeFactors, s ≤ ι) (θ : 2 * r ^ 2 * x ≤ f)
    (ε : W * R ^ 2 ≤ ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (h : Ψ r → ℕ) (γ : Function.Injective h) (y : ∀ i, h i ≤ 2 * r ^ 2)
    (D : Ξ (Ψ r → ℕ))
    (c : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    (l : (Ψ r → ℕ) → ℝ) (Λ : ℝ) (ζ : 0 ≤ Λ) (ξ : ∀ d ∈ D, |l d| ≤ Λ)
    (M : ℕ → ℝ)
    (ν : ∀ m ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Coprime m B → ∀ a : (Φ m)ˣ,
      |(((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) -
        (((Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / m.totient| ≤ M m) :
    let P := (Ioc (x / 2) x).filter Nat.Prime
    let T := Icc (-(f : ℤ)) (f : ℤ)
    let G_W := ∏ s ∈ W.primeFactors, (s - (univ.image (λ i : Ψ r ↦ (h i : Φ s))).card)
    let Q1 := ∑ d ∈ D, ∑ e ∈ D,
      if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then
        l d * l e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0
    let Q2 (i₀ : Ψ r) := ∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
      if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then
        l d * l e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0
    let E_BV := ∑ m ∈ (Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (λ m ↦ Coprime m B), M m
    ∃ w : ℕ → ℤ → ℝ,
      (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ ((R : ℝ) * Λ) ^ 2) ∧
        |(∑ n ∈ T, w p n) - ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) * Q1| ≤ (W : ℝ) * (∑ d ∈ D, |l d|) ^ 2) ∧
      (∀ q ∈ (Ioc x f).filter Nat.Prime,
        |(∑ p ∈ P, ∑ i, w p ((q : ℤ) - (h i : ℤ) * p)) - ((G_W : ℝ) / W.totient) * P.card * ∑ i₀, Q2 i₀| ≤
          (r : ℝ) * W * Λ ^ 2 * √((2 * (x : ℝ) / W.totient) *
            exp (18 * (r : ℝ) ^ 2 * ∑ s ∈ ϑ (R ^ 2) \ ϑ ι, (1 : ℝ) / s) * E_BV)) := by
  intro P T G_W Q1 Q2 E_BV
  have : NeZero W := ⟨v.ne_zero⟩
  have υ : 1 ≤ W := ϰ v.ne_zero
  let cp (d e : Ψ r → ℕ) := ∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)
  let L (d e : Ψ r → ℕ) := ∏ i, Nat.lcm (d i) (e i)
  refine ⟨ł h T W D l, λ p hp ↦ ?_, λ q hq ↦ ?_⟩
  · have V := (Ë hp).2
    have f6 : R < p := κ.trans (mem_Ioc.mp (Ë hp).1).1
    have m4 : ∀ s ∈ W.primeFactors, ¬ s ∣ p := λ s hs b4 ↦ by
      have := (V.eq_one_or_self_of_dvd s b4).resolve_left (ϱ hs).ne_one
      have := α s hs; have := (mem_Ioc.mp (Ë hp).1).1; omega
    refine ⟨λ n ↦ by dsimp only [ł]; split_ifs <;> positivity,
      λ n hn ↦ by dsimp only [ł]; rw [ite_eq_right λ h ↦ hn h.1], λ n ↦ ?_, ?_⟩
    · dsimp only [ł]; split_ifs with hcond
      · set F := D.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ n + (h i : ℤ) * p)
        have e3 : F.card ≤ R := by
          have f1 : ĉ (λ d : Ψ r → ℕ ↦ ∏ i, d i) (F : Set _) := λ d Y e he e1 ↦ funext λ i ↦ by
            obtain ⟨h5, m0⟩ := Ë Y; obtain ⟨e2, g9⟩ := Ë he
            have ψ := c d h5; have a1 := c e e2
            have k5 : ∀ a b, a ≠ b → Coprime (d a) (e b) := λ a b m2 ↦
              ő o η V f6 h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 m2 (m0 a) (g9 b)
            dsimp only at e1
            have h1 : d i ∣ e i := (ü λ j hj ↦ k5 i j (Ñ hj).1.symm).dvd_of_dvd_mul_right
              (by rw [mul_prod_erase univ e (ß i)]; exact e1 ▸ à d (ß i))
            have Z : e i ∣ d i := (ü λ j hj ↦ (k5 j i (Ñ hj).1).symm).dvd_of_dvd_mul_right
              (by rw [mul_prod_erase univ d (ß i)]; exact e1.symm ▸ à e (ß i))
            exact Nat.dvd_antisymm h1 Z
          simpa using card_le_card_of_injOn (λ d : Ψ r → ℕ ↦ ∏ i, d i) (λ d Y ↦
            Î ⟨prod_pos λ i _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one ((c d (Ë Y).1).1 i), (c d (Ë Y).1).2.2.2⟩) f1
        have f5 : |∑ d ∈ F, l d| ≤ (R : ℝ) * Λ :=
          (ì _ _).trans ((ç λ d Y ↦ ξ d (Ë Y).1).trans (by
            rw [ĥ, Ĝ]; exact Û (by exact_mod_cast e3) ζ))
        rw [← sq_abs]; exact ê (ï _) f5 2
      · positivity
    · let cnt (d e : Ψ r → ℕ) := (T.filter (λ n ↦ (∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W)) ∧
        ∀ i : Ψ r, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * p)).card
      have a5 : ∑ n ∈ T, ł h T W D l p n = ∑ d ∈ D, ∑ e ∈ D, l d * l e * (cnt d e : ℝ) := by
        rw [á rfl λ n hn ↦ show ł h T W D l p n = if (∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W)) then
          (∑ d ∈ D.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ n + (h i : ℤ) * p), l d) ^ 2 else 0 by dsimp only [ł]; simp [hn]]
        convert Ű T (λ n ↦ ∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W)) (λ n i ↦ n + (h i : ℤ) * p) D l
      have a8 : ∀ d ∈ D, ∀ e ∈ D, |(cnt d e : ℝ) - if cp d e then ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) else 0| ≤ W := λ d Y e he ↦ by
        have ψ := c d Y; have a1 := c e he
        by_cases hcross : cp d e
        · rw [ite_eq_left hcross]
          obtain ⟨X, ω, _, _, _, τ⟩ := Ř t ψ a1 hcross
          set m : Ψ r → ℕ := λ i ↦ Nat.lcm (d i) (e i); set Q := ∏ i, m i
          obtain ⟨c_Q, c5⟩ := ἕ univ m (λ i _ j _ h9 ↦ X i j h9) (λ i ↦ -((h i : ℤ) * p))
          let G1 := (univ : Ξ (Φ W)).filter (λ a ↦ ∀ i : Ψ r, IsUnit (a + (h i : Φ W) * p))
          have m7 : G1.card = G_W := ἠ v m4 h
          let A := ZMod.chineseRemainder τ
          have a0 : cnt d e = ∑ a ∈ G1, (T.filter (λ n : ℤ ↦ (n : Φ (W * Q)) = A.symm (a, c_Q))).card := by
            dsimp only [cnt]; rw [← card_biUnion]
            · congr 1; ext n; simp only [đ, mem_biUnion, G1, ß, ĵ]
              refine ⟨λ ⟨hnT, hU, hdvd⟩ ↦ ⟨(n : Φ W), λ i ↦ by simpa using hU i, hnT, A.injective (by
                  rw [map_intCast, A.apply_symm_apply]; exact Prod.ext rfl ((c5 n).mpr λ i _ ↦ by simpa [sub_neg_eq_add] using hdvd i))⟩,
                λ ⟨a, haU, hnT, hmod⟩ ↦ ?_⟩
              have Z := Ć A hmod; rw [map_intCast, A.apply_symm_apply] at Z
              have a4 : (n : Φ W) = a := Ć Prod.fst Z
              exact ⟨hnT, λ i ↦ by simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, a4] using haU i,
                λ i ↦ by simpa [sub_neg_eq_add] using (c5 n).mp (Ć Prod.snd Z) i (ß i)⟩
            · intro a₁ _ a₂ _ a2; rw [Function.onFun, disjoint_left]; intro n h1 Z
              exact a2 (Ć Prod.fst (A.symm.injective ((Ë h1).2.symm.trans (Ë Z).2)))
          rw [a0, Nat.cast_sum, show ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) =
            ∑ _a ∈ G1, (((f : ℤ) - -(f : ℤ) + 1 : ℤ) : ℝ) / ((W * Q : ℕ) : ℝ) by
              rw [sum_const, m7, nsmul_eq_mul]; dsimp only [L, Q, m]; push_cast; ring, ← ĕ]
          refine (ì _ _).trans ((ç λ a _ ↦
            ũ (a := -(f : ℤ)) (b := f) (by omega) (Nat.mul_pos υ ω) _).trans ?_)
          simpa using (by exact_mod_cast (card_le_univ G1).trans_eq (ZMod.card W) : (G1.card : ℝ) ≤ W)
        · rw [ite_eq_right hcross, sub_zero]
          have h0 : cnt d e = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr λ n _ ⟨_, hdvd⟩ ↦ by
            dsimp only [cp] at hcross; push Not at hcross; obtain ⟨i, j, h9, c9⟩ := hcross
            exact c9 (ő o η V f6 h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 h9
              ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans (hdvd i))
              ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)).trans (hdvd j))))
          rw [h0, ę, abs_zero]; positivity
      rw [a5, show ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) * Q1 =
        ∑ d ∈ D, ∑ e ∈ D, l d * l e * (if cp d e then ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) else 0) by
          dsimp only [Q1, cp, L]; simp_rw [mul_sum]; refine á rfl λ _ _ ↦ á rfl λ _ _ ↦ by split_ifs <;> ring,
        ← ĕ]
      have h6 : |∑ d ∈ D, ((∑ e ∈ D, l d * l e * (cnt d e : ℝ)) -
          ∑ e ∈ D, l d * l e * (if cp d e then ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) else 0))| ≤
          ∑ d ∈ D, ∑ e ∈ D, |l d * l e| * (W : ℝ) :=
        (ì _ _).trans (ç λ d Y ↦ by
          rw [← ĕ]; exact (ì _ _).trans (ç λ e he ↦ by
            rw [← mul_sub, Ħ]; exact Ü (a8 d Y e he) (ï _)))
      refine h6.trans_eq ?_; simp_rw [Ħ, Ĩ, ← Ē]; rw [← ē, sq, ← ē]; ring
  · rw [Ĳ, Ē, ← ĕ]
    set g0 : ℝ := (W : ℝ) * Λ ^ 2 * √((2 * (x : ℝ) / W.totient) *
      exp (18 * (r : ℝ) ^ 2 * ∑ s ∈ ϑ (R ^ 2) \ ϑ ι, (1 : ℝ) / s) * E_BV)
    refine (ì _ _).trans ((sum_le_sum (g := λ _ ↦ g0) λ i₀ _ ↦ ?_).trans_eq
      (by rw [ĥ, Ě, Ç, Ĝ]; dsimp only [g0]; ring))
    have g2 : 4 ≤ x := by omega
    have b7 := mem_Ioc.mp (Ë hq).1; have h7 := (Ë hq).2
    have m3 : ∀ s ∈ W.primeFactors, ¬ s ∣ q := λ s hs b5 ↦ by
      have := (h7.eq_one_or_self_of_dvd s b5).resolve_left (ϱ hs).ne_one; have := α s hs; omega
    let D1 := D.filter (λ d ↦ d i₀ = 1)
    let φ (p : ℕ) (i : Ψ r) : ℤ := (q : ℤ) + ((h i : ℤ) - h i₀) * p
    let cnt2 (d e : Ψ r → ℕ) := (P.filter (λ p : ℕ ↦ (∀ i, IsUnit ((φ p i : ℤ) : Φ W)) ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ φ p i)).card
    have a5 : ∑ p ∈ P, ł h T W D l p ((q : ℤ) - (h i₀ : ℤ) * p) = ∑ d ∈ D1, ∑ e ∈ D1, l d * l e * (cnt2 d e : ℝ) := by
      rw [á rfl λ p hp ↦ show ł h T W D l p ((q : ℤ) - (h i₀ : ℤ) * p) =
        if (∀ i, IsUnit ((φ p i : ℤ) : Φ W)) then (∑ d ∈ D1.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ φ p i), l d) ^ 2 else 0 by
          have e0 : (q : ℤ) - (h i₀ : ℤ) * p ∈ T := by
            have := (Nat.mul_le_mul (y i₀) (mem_Ioc.mp (Ë hp).1).2).trans θ; exact Î ⟨by omega, by omega⟩
          have k3 : ∀ i : Ψ r, (q : ℤ) - (h i₀ : ℤ) * p + (h i : ℤ) * p = φ p i := λ i ↦ by dsimp only [φ]; ring
          dsimp only [ł]; simp_rw [k3, e0, true_and]
          by_cases hU : ∀ i, IsUnit ((φ p i : ℤ) : Φ W)
          · rw [ite_eq_left hU, ite_eq_left hU]; congr 1; refine á ?_ λ _ _ ↦ rfl; ext d; simp only [D1, mem_filter]
            refine ⟨λ ⟨h5, hdvd⟩ ↦ ⟨⟨h5, ?_⟩, hdvd⟩, λ ⟨⟨h5, _⟩, hdvd⟩ ↦ ⟨h5, hdvd⟩⟩
            have ψ := c d h5
            have m1 : d i₀ ≤ R := (Â (prod_pos λ k _ ↦ ψ.1 k) (à d (ß i₀))).trans ψ.2.2.2
            rcases h7.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp (by simpa [φ] using hdvd i₀)) with h1 | hq'
            · exact h1
            · omega
          · rw [ite_eq_right hU, ite_eq_right hU]]
      convert Ű P (λ p ↦ ∀ i, IsUnit ((φ p i : ℤ) : Φ W)) φ D1 l
    let E (m : ℕ) : ℝ := min (M m) (2 * (x : ℝ) / m.totient)
    have b1 : ∀ m ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Coprime m B → 0 ≤ M m := λ m hm hB ↦ (ï _).trans (ν m hm hB 1)
    have b2 : ∀ m ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Coprime m B → 0 ≤ E m := λ m hm hB ↦ le_min (b1 m hm hB) (by positivity)
    have S : ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ x := Nat.floor_le_of_le
      ((rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x) : (1 : ℝ) ≤ x) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one _))
    have a8 : ∀ d ∈ D1, ∀ e ∈ D1, |(cnt2 d e : ℝ) - if cp d e then ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) else 0| ≤
        if cp d e then (W : ℝ) * E (W * L d e) else 0 := λ d Y e he ↦ by
      obtain ⟨h5, f4⟩ := Ë Y; obtain ⟨e2, f3⟩ := Ë he
      have ψ := c d h5; have a1 := c e e2
      by_cases hcross : cp d e
      · rw [ite_eq_left hcross, ite_eq_left hcross]
        obtain ⟨X, ω, a9, _, k4, τ⟩ := Ř t ψ a1 hcross
        set m : Ψ r → ℕ := λ i ↦ Nat.lcm (d i) (e i); set Q := ∏ i, m i
        have H : W * Q ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ := Î ⟨Nat.mul_pos υ ω, (Nat.mul_le_mul_left W a9).trans ε⟩
        have U : Coprime (W * Q) B := δ.mul_left (k4.coprime_dvd_right β)
        have a6 : ∀ i : Ψ r, ∃ u : (Φ (m i))ˣ, ∀ p : ℕ, ((m i : ℤ) ∣ φ p i) ↔ (p : Φ (m i)) = u := λ i ↦ by
          by_cases hi : i = i₀
          · subst hi; have g7 : m i = 1 := by simp [m, f4, f3]
            exact ⟨1, λ p ↦ by rw [g7]; simp [Subsingleton.elim (p : Φ 1) 1]⟩
          · have a3 : 1 ≤ m i := lcm_pos (ψ.1 i) (a1.1 i)
            have h8 := k4.coprime_dvd_left (à m (ß i))
            have b6 : q.Coprime (m i) := h7.coprime_iff_not_dvd.mpr λ g4 ↦ by
              have := (Â ω (à m (ß i))).trans a9
              have := ((Nat.le_mul_of_pos_left _ υ).trans ε).trans S; have := Â a3 g4; have := b7.1; omega
            have c0 : (((h i : ℤ) - h i₀).natAbs).Coprime (m i) := by
              rw [Nat.coprime_iff_gcd_eq_one]; by_contra a2
              obtain ⟨s, b4, b5⟩ := Nat.exists_prime_and_dvd a2
              have g3 : ι < s := by by_contra hle; exact b4.not_dvd_one (h8.gcd_eq_one ▸ ς (b5.trans (Å _ _)) (o s b4 (not_lt.mp hle)))
              have e8 : ((h i : ℤ) - h i₀).natAbs ≠ 0 := λ h0 ↦ hi (γ (by exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)))
              have := Â (ϰ e8) (b5.trans (Ä _ _))
              have := y i; have := y i₀; omega
            have k9 : IsUnit (q : Φ (m i)) := (ZMod.isUnit_iff_coprime q (m i)).mpr b6
            have c2 : IsUnit (((h i : ℤ) - h i₀ : ℤ) : Φ (m i)) := by
              have hu := (ZMod.isUnit_iff_coprime _ (m i)).mpr c0
              rcases Int.natAbs_eq ((h i : ℤ) - h i₀) with hp | hn
              · rw [hp]; simpa using hu
              · rw [hn, Int.cast_neg]; simpa using hu.neg
            let ud := c2.unit; let u := (-1 : (Φ (m i))ˣ) * k9.unit * ud⁻¹
            refine ⟨u, λ p ↦ ?_⟩
            dsimp only [φ]; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            have k2 : (u : Φ (m i)) = -((q : Φ (m i)) * (↑ud⁻¹ : Φ (m i))) := by
              change ((-1 : Φ (m i)) * k9.unit) * ↑ud⁻¹ = _; rw [k9.unit_spec]; ring
            have h4 : (ud : Φ (m i)) = (h i : Φ (m i)) - h i₀ := by dsimp only [ud]; rw [c2.unit_spec]; push_cast; rfl
            refine ⟨λ h0 ↦ ?_, λ c8 ↦ by rw [c8, k2, ← h4, show (q : Φ (m i)) + ud * -(q * ↑ud⁻¹) = q - q * (ud * ↑ud⁻¹) by ring, Units.mul_inv]; ring⟩
            have Z := Ć (λ z : Φ (m i) ↦ (↑ud⁻¹ : Φ (m i)) * z) (show (ud : Φ (m i)) * p = -(q : Φ (m i)) by rw [h4]; exact eq_neg_of_add_eq_zero_right h0)
            rw [← Ĩ, Units.inv_mul, ĝ] at Z; rw [Z, k2]; ring
        let ui i := Classical.choose (a6 i)
        have hui i := Classical.choose_spec (a6 i)
        obtain ⟨u_Q, c3⟩ := ž univ m (λ i _ j _ h9 ↦ X i j h9) ui
        let G2 := (univ : Ξ ((Φ W)ˣ)).filter (λ u : (Φ W)ˣ ↦ ∀ i : Ψ r, IsUnit ((q : Φ W) + ((h i : Φ W) - h i₀) * (u : Φ W)))
        have m6 : G2.card = G_W := ἡ v m3 h i₀
        let A := ZMod.chineseRemainder τ
        let combU (uW : (Φ W)ˣ) : (Φ (W * Q))ˣ := Units.map A.symm.toMonoidHom
          ⟨((uW : Φ W), (u_Q : Φ Q)), ((↑uW⁻¹ : Φ W), (↑u_Q⁻¹ : Φ Q)), by ext <;> simp, by ext <;> simp⟩
        have hcv uW : A (combU uW : Φ (W * Q)) = ((uW : Φ W), (u_Q : Φ Q)) := A.apply_symm_apply _
        have a0 : cnt2 d e = ∑ uW ∈ G2, ((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ (W * Q)) = combU uW)).card := by
          dsimp only [cnt2]; rw [← card_biUnion]
          · congr 1; ext p; simp only [đ, mem_biUnion, P, G2, ß, ĵ]
            refine ⟨λ ⟨⟨hpI, V⟩, hU, hdvd⟩ ↦ ?_, λ ⟨uW, huW, hpI, V, hmod⟩ ↦ ?_⟩
            · have b8 : p.Coprime W := V.coprime_iff_not_dvd.mpr λ g6 ↦ by
                have := α p (mem_primeFactors.mpr ⟨V, g6, v.ne_zero⟩); have := (mem_Ioc.mp hpI).1; omega
              have c7 := (ZMod.isUnit_iff_coprime p W).mpr b8
              refine ⟨c7.unit, λ i ↦ by rw [c7.unit_spec]; simpa [φ] using hU i, hpI, V, A.injective ?_⟩
              rw [map_natCast, hcv]; exact Prod.ext c7.unit_spec.symm ((c3 p).mpr λ i _ ↦ (hui i p).mp (hdvd i))
            · have Z := Ć A hmod; rw [map_natCast, hcv] at Z
              have a4 : (p : Φ W) = (uW : Φ W) := Ć Prod.fst Z
              exact ⟨⟨hpI, V⟩, λ i ↦ by simpa [φ, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, a4] using huW i,
                λ i ↦ (hui i p).mpr ((c3 p).mp (Ć Prod.snd Z) i (ß i))⟩
          · intro u₁ _ u₂ _ a2; rw [Function.onFun, disjoint_left]; intro p h1 Z
            have h3 := Ć A ((Ë h1).2.2.symm.trans (Ë Z).2.2)
            rw [hcv, hcv] at h3; exact a2 (Units.ext (Ć Prod.fst h3))
        rw [a0, Nat.cast_sum, show ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) =
          ∑ _uW ∈ G2, (P.card : ℝ) / (W * Q).totient by
            rw [sum_const, m6, Ĝ, totient_mul τ]; dsimp only [L, Q, m]; push_cast; ring, ← ĕ]
        have c1 : (G2.card : ℝ) ≤ W := by exact_mod_cast ((card_le_univ G2).trans_eq (ZMod.card_units_eq_totient W)).trans (totient_le W)
        refine (ì _ _).trans ((ç λ uW _ ↦
          le_min (ν _ H U (combU uW))
            (ű g2 (Nat.mul_pos υ ω) ((Í H).2.trans S) (combU uW))).trans ?_)
        rw [ĥ, Ĝ]; exact Û c1 (b2 _ H U)
      · rw [ite_eq_right hcross, ite_eq_right hcross, sub_zero]
        have h0 : cnt2 d e = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr λ p hp ⟨_, hdvd⟩ ↦ by
          dsimp only [cp] at hcross; push Not at hcross; obtain ⟨i, j, h9, c9⟩ := hcross
          have k3 : ∀ k, φ p k = ((q : ℤ) - (h i₀ : ℤ) * p) + (h k : ℤ) * p := λ k ↦ by dsimp only [φ]; ring
          exact c9 (ő o η (Ë hp).2 (κ.trans (mem_Ioc.mp (Ë hp).1).1)
            h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 h9
            (k3 i ▸ (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans (hdvd i))
            (k3 j ▸ (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)).trans (hdvd j))))
        rw [h0, ę, abs_zero]
    set N := (D ×ˢ D).filter (λ C ↦ cp C.1 C.2)
    set Qs := (Icc 1 (R ^ 2)).filter (λ Q ↦ Squarefree Q ∧ Q.Coprime K)
    have G : ∀ C ∈ N, L C.1 C.2 ∈ Qs := λ C O ↦ by
      obtain ⟨g5, k5⟩ := Ë O; obtain ⟨h1, Z⟩ := Ï g5
      obtain ⟨_, m5, f8, f7, J, _⟩ := Ř t (c _ h1) (c _ Z) k5
      exact Ì ⟨Î ⟨m5, f8⟩, f7, J⟩
    have χ : ∀ Q ∈ Qs, 0 ≤ E (W * Q) := λ Q hQ ↦ by
      obtain ⟨b0, _, J⟩ := Ë hQ
      exact b2 _ (Î ⟨Nat.mul_pos υ (Í b0).1, (Nat.mul_le_mul_left W (Í b0).2).trans ε⟩)
        (δ.mul_left (J.coprime_dvd_right β))
    have c6 : |(∑ p ∈ P, ł h T W D l p ((q : ℤ) - (h i₀ : ℤ) * p)) - ((G_W : ℝ) / W.totient) * P.card * Q2 i₀| ≤
        (W : ℝ) * Λ ^ 2 * ∑ C ∈ N, E (W * L C.1 C.2) := by
      rw [a5, show ((G_W : ℝ) / W.totient) * P.card * Q2 i₀ =
        ∑ d ∈ D1, ∑ e ∈ D1, l d * l e * (if cp d e then ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) else 0) by
          dsimp only [Q2, D1, cp, L]; simp_rw [mul_sum]; refine á rfl λ _ _ ↦ á rfl λ _ _ ↦ by split_ifs <;> ring,
        ← ĕ]
      have h6 : |∑ d ∈ D1, ((∑ e ∈ D1, l d * l e * (cnt2 d e : ℝ)) -
          ∑ e ∈ D1, l d * l e * (if cp d e then ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) else 0))| ≤
          ∑ d ∈ D1, ∑ e ∈ D1, if cp d e then (W : ℝ) * Λ ^ 2 * E (W * L d e) else 0 :=
        (ì _ _).trans (ç λ d Y ↦ by
          rw [← ĕ]; refine (ì _ _).trans (ç λ e he ↦ ?_)
          rw [← mul_sub, Ħ]
          have f0 : |l d * l e| ≤ Λ ^ 2 := by rw [Ħ, sq]; exact é (ξ d (Ë Y).1) (ξ e (Ë he).1) (ï _) ζ
          have h1 := Ü (a8 d Y e he) (ï (l d * l e))
          split_ifs at h1 ⊢ with k5
          · have := Û f0 (ä (Á W) (χ _ (G (d, e) (Ì ⟨Ð ⟨(Ë Y).1, (Ë he).1⟩, k5⟩))))
            linarith
          · simpa using h1)
      refine h6.trans ?_; rw [← sum_product', ← Ĕ, Ē]
      exact Ú (λ C O ↦ by rw [đ, mem_product] at O ⊢; exact ⟨⟨(Ë O.1.1).1, (Ë O.1.2).1⟩, O.2⟩)
        (λ C O _ ↦ ä (by positivity) (χ _ (G C O)))
    have b9 : ∑ C ∈ N, E (W * L C.1 C.2) ≤ ∑ Q ∈ Qs, ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) := by
      rw [← sum_fiberwise_of_maps_to G]
      refine ç λ Q hQ ↦ ?_
      rw [á rfl λ C O ↦ by rw [(Ë O).2], ĥ, Ĝ]
      have f2 : N.filter (λ C ↦ L C.1 C.2 = Q) = (D ×ˢ D).filter (λ C ↦ cp C.1 C.2 ∧ L C.1 C.2 = Q) := by ext C; simp [N, mem_filter, and_assoc]
      exact Û (by rw [f2]; exact_mod_cast Ἒ D (λ d Y ↦ (c d Y).2.1) Q (Ë hQ).2.1) (χ Q hQ)
    refine c6.trans (Ü (b9.trans ?_) (ä (Á W) (í Λ)))
    rw [← sqrt_sq (å λ Q hQ ↦ ä (by positivity) (χ Q hQ))]
    refine sqrt_le_sqrt ?_
    rw [á rfl λ Q hQ ↦ show ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) =
      (((3 * (r : ℝ)) ^ Q.primeFactors.card) * √(E (W * Q))) * √(E (W * Q)) by rw [mul_assoc, mul_self_sqrt (χ Q hQ)]]
    refine (sum_mul_sq_le_sq_mul_sq Qs _ _).trans (é ?_ ?_ (å λ _ _ ↦ í _) (by positivity))
    · refine (ç λ Q hQ ↦ ?_).trans ((mul_sum _ _ _).symm.trans_le (Ü (ſ o) (by positivity)))
      have τ : W.Coprime Q := ((Ë hQ).2.2.coprime_dvd_right t).symm
      rw [mul_pow, sq_sqrt (χ Q hQ), ← pow_mul, mul_comm Q.primeFactors.card 2, pow_mul, show (3 * (r : ℝ)) ^ 2 = 9 * (r : ℝ) ^ 2 by ring]
      have f9 : E (W * Q) ≤ (2 * (x : ℝ) / W.totient) / Q.totient := (min_le_right _ _).trans_eq (by rw [totient_mul τ]; push_cast; ring)
      linarith [Ü f9 (by positivity : 0 ≤ (9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card),
        show (9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card * ((2 * (x : ℝ) / W.totient) / Q.totient) = (2 * (x : ℝ) / W.totient) * ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card / Q.totient) by ring]
    · refine (ç λ Q hQ ↦ by rw [sq_sqrt (χ Q hQ)]; exact min_le_left _ _).trans
        ((sum_image λ a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left υ h).symm.trans_le
          (Ú (λ m hm ↦ by
            obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hm; obtain ⟨b0, _, J⟩ := Ë hQ
            exact Ì ⟨Î ⟨Nat.mul_pos υ (Í b0).1, (Nat.mul_le_mul_left W (Í b0).2).trans ε⟩,
              δ.mul_left (J.coprime_dvd_right β)⟩)
            λ m hm _ ↦ b1 m (Ë hm).1 (Ë hm).2))
lemma Ŗ {s c : ℝ} (hs : 10 ^ 6 ≤ s) {a b : ℕ} (hc : c ≤ 10 ^ 6) (hab : a + 1 ≤ b) :
    c * s ^ a ≤ s ^ b :=
  (Û (hc.trans hs) (by positivity)).trans
    ((pow_succ' s a).symm ▸ pow_le_pow_right₀ (by linarith) hab)
lemma spow' {s : ℝ} (hs : 10 ^ 6 ≤ s) {a b : ℕ} (hab : a ≤ b) : s ^ a ≤ s ^ b :=
  pow_le_pow_right₀ (by linarith) hab
lemma ŝ {s : ℝ} (a : 10 ^ 6 ≤ s) {b : ℕ} (c : 1 ≤ b) : s ≤ s ^ b := by
  simpa using spow' a c
lemma Ţ {t : ℝ} (b : 0 ≤ t) (a : t ≤ 1 / 2) : exp (-2 * t) ≤ 1 - t := by
  have c : 1 ≤ (1 - t) * exp (2 * t) :=
    (by nlinarith : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t)).trans
      (Ü (by linarith [ó (2 * t)]) (by linarith))
  rw [show -2 * t = -(2 * t) by ring, exp_neg, inv_le_iff_one_le_mul₀' (ā _)]; linarith
lemma Ź (N : ℕ) (a : 1 ≤ N) : ∏ k ∈ Icc 2 N, (1 - (1 : ℝ) / k) = 1 / N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (zero_le m) with rfl | hm
    · simp
    · rw [show Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) by ext k; simp; omega, prod_insert (by simp), ih hm]
      have : (0 : ℝ) < m := by exact_mod_cast hm
      push_cast; field_simp; ring
lemma Ū {W b : ℕ} (c : 1 ≤ W) (d : 1 ≤ b)
    (a : ∀ s ∈ W.primeFactors, s ≤ b) : 1 / (b : ℝ) ≤ (W.totient : ℝ) / W := by
  have e : (0 : ℝ) < W := by exact_mod_cast c
  have f : (W.totient : ℝ) / W = ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := by
    have l := Ć (λ q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at l; rw [l, mul_div_cancel_left₀ _ e.ne']
    exact â rfl λ _ _ ↦ by rw [Į]
  rw [f, ← Ź b d, ← prod_sdiff (λ p h ↦ Î ⟨(ϱ h).two_le, a p h⟩ : W.primeFactors ⊆ Icc 2 b)]
  have j : ∀ k : ℕ, 2 ≤ k → 0 ≤ 1 - (1 : ℝ) / k ∧ 1 - (1 : ℝ) / k ≤ 1 := λ k g ↦ by
    have : (2 : ℝ) ≤ k := by exact_mod_cast g
    exact ⟨by rw [sub_nonneg, ø (by linarith)]; linarith, by linarith [show (0 : ℝ) ≤ 1 / k by positivity]⟩
  exact mul_le_of_le_one_left (æ λ p h ↦ (j p (ϱ h).two_le).1)
    (prod_le_one₀ (λ k g ↦ (j k (Í (mem_sdiff.mp g).1).1).1) (λ k g ↦ (j k (Í (mem_sdiff.mp g).1).1).2))
lemma ō {N : ℕ} {L U : ℝ} (a : U = log L) (b : (N : ℝ) + 3 ≤ exp L) :
    ∑ p ∈ ϑ N, (1 : ℝ) / p ≤ 4 * U + 10 := by
  have e := (ţ N).2
  have c : log ((N + 3 : ℕ) : ℝ) ≤ L := by push_cast; exact (log_le_iff_le_exp (by positivity)).mpr b
  have d : log (log ((N + 3 : ℕ) : ℝ)) ≤ U := a ▸ ñ (log_pos (by exact_mod_cast (by omega : 1 < N + 3))) c
  linarith
lemma Ŷ {W B a : ℕ} {U : ℝ} (j : 2 ≤ a) (e : 10 ≤ U) (c : log (a : ℝ) ≤ U)
    (b : Squarefree W) (d : ∀ s ∈ W.primeFactors, s ≤ a) (g : B = 1 ∨ B.Prime) :
    1 + ∑ p ∈ (W * B).primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 := by
  have u : B ≠ 0 := by rcases g with rfl | hBp; exact one_ne_zero; exact hBp.ne_zero
  let f : ℕ → ℝ := λ p ↦ log (p : ℝ) / ((p : ℝ) - 1)
  have m : ∀ p : ℕ, p.Prime → 0 ≤ f p := λ p l ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast l.two_le
    exact ã (ò (by linarith)) (by linarith)
  have k : (W * B).primeFactors ⊆ ϑ a ∪ B.primeFactors := λ p l ↦ by
    rw [Nat.primeFactors_mul b.ne_zero u, mem_union] at l; rw [mem_union]
    exact l.imp (λ v ↦ Ö ⟨d p v, ϱ v⟩) id
  have n : ∑ p ∈ (W * B).primeFactors, f p ≤ (∑ p ∈ ϑ a, f p) + ∑ p ∈ B.primeFactors, f p := by
    have w := Ú k (f := f) λ p l _ ↦
      (mem_union.mp l).elim (λ h ↦ m p (Õ h).2) (λ h ↦ m p (ϱ h))
    have z := sum_union_inter (s₁ := ϑ a) (s₂ := B.primeFactors) (f := f)
    linarith [sum_nonneg (s := ϑ a ∩ B.primeFactors) (f := f) λ p l ↦ m p (Õ (mem_inter.mp l).1).2]
  have q : ∑ p ∈ B.primeFactors, f p ≤ 1 := by
    rcases g with rfl | hBp
    · simp
    · rw [hBp.primeFactors, sum_singleton]; have : (2 : ℝ) ≤ B := by exact_mod_cast hBp.two_le
      dsimp only [f]; rw [ø (by linarith)]; exact log_le_sub_one_of_pos (by linarith)
  have o : ∑ p ∈ ϑ a, f p ≤ 6 * (2 * U + 1) := by
    have r : ∀ p ∈ ϑ a, f p ≤ 2 * (log (p : ℝ) / p) := λ p l ↦ by
      have x : (2 : ℝ) ≤ p := by exact_mod_cast (Õ l).2.two_le
      dsimp only [f]; rw [mul_div_assoc', ô (by linarith) (by linarith)]
      nlinarith [ò (by linarith : (1 : ℝ) ≤ p)]
    have t : (Nat.log 2 a : ℝ) ≤ 2 * U := by
      have w : (Nat.log 2 a : ℝ) * log 2 ≤ log (a : ℝ) := by
        rw [← log_pow]; exact ñ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      nlinarith only [w, c, log_two_gt_d9]
    have y := (ç r).trans_eq (mul_sum _ _ _).symm
    linarith [(ţ a).1]
  nlinarith
lemma Ἓ {r W f : ℕ} {L U : ℝ} (d : 16 ≤ r) (g : U = log L) (b : (f : ℝ) + 3 ≤ exp L)
    (a : Squarefree W) (c : ∀ s ∈ W.primeFactors, s ≤ f)
    (h : Ψ r → ℕ) (e : ∀ i, (h i).Prime ∧ r < h i ∧ h i ≤ 2 * r ^ 2) :
    let G_W := ∏ s ∈ W.primeFactors, (s - (univ.image (λ i ↦ (h i : Φ s))).card)
    exp (-3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) * (4 * U + 10)) ≤ (G_W : ℝ) / W := by
  intro G_W
  let ω : ℕ → ℕ := λ s ↦ (univ.image (λ i ↦ (h i : Φ s))).card
  have m : ∀ s, ω s ≤ r := λ s ↦ card_image_le.trans (by simp)
  have w : (G_W : ℝ) / W = ∏ s ∈ W.primeFactors, ((s - ω s : ℕ) : ℝ) / s := by
    dsimp only [G_W, ω]; conv_lhs => arg 2; rw [← ϵ a]
    rw [Ė, Ė, Ĭ]
  rw [w, ← prod_filter_mul_prod_filter_not W.primeFactors (λ s ↦ s ≤ 2 * r ^ 2)]
  set z := W.primeFactors.filter (λ s ↦ s ≤ 2 * r ^ 2)
  set ζ := W.primeFactors.filter (λ s ↦ ¬ s ≤ 2 * r ^ 2)
  have o : ∀ s ∈ W.primeFactors, ω s < s := λ s k ↦ by
    have n := ϱ k; have : NeZero s := ⟨n.ne_zero⟩
    by_cases hsr : s ≤ r
    · have ρ : (0 : Φ s) ∉ univ.image (λ i ↦ (h i : Φ s)) := by
        rw [mem_image]; rintro ⟨i, _, ι⟩
        have := ((e i).1.eq_one_or_self_of_dvd s ((ZMod.natCast_eq_zero_iff (h i) s).mp ι)).resolve_left n.ne_one
        have := (e i).2.1; omega
      have δ := card_le_card (s := univ.image (λ i ↦ (h i : Φ s))) (t := (univ : Ξ (Φ s)).erase 0)
        λ x ν ↦ Ò ⟨λ σ ↦ ρ (σ ▸ ν), ß x⟩
      rw [card_erase_of_mem (ß _), Ě, ZMod.card s] at δ; have := n.pos; exact lt_of_le_of_lt δ (by omega)
    · have := m s; omega
  have p : exp (-3 * (r : ℝ) ^ 2) ≤ ∏ s ∈ z, ((s - ω s : ℕ) : ℝ) / s := by
    have ξ : ∏ s ∈ z, (1 : ℝ) / s ≤ ∏ s ∈ z, ((s - ω s : ℕ) : ℝ) / s :=
      è (λ _ _ ↦ by positivity) λ s k ↦
        Ý (by exact_mod_cast (by have := o s (Ë k).1; omega : 1 ≤ s - ω s)) (Á s)
    have l : ∏ s ∈ z, (s : ℝ) ≤ (4 : ℝ) ^ (2 * r ^ 2) := by
      have q : z ⊆ ϑ (2 * r ^ 2) := λ s k ↦
        Ö ⟨(Ë k).2, ϱ (Ë k).1⟩
      have γ := Â (prod_pos λ s k ↦ (Õ k).2.pos) (ú _ _ id q)
      exact (show ∏ s ∈ z, (s : ℝ) ≤ ∏ s ∈ ϑ (2 * r ^ 2), (s : ℝ) by rw [← Ė, ← Ė]; exact_mod_cast γ).trans (ŷ (2 * r ^ 2))
    have y : (4 : ℝ) ^ (2 * r ^ 2) ≤ exp (3 * (r : ℝ) ^ 2) := by
      have θ : log (4 : ℝ) ≤ 3 / 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [Ď]
      rw [← ķ, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ĩ]
      exact ð (by push_cast; nlinarith [í (r : ℝ)])
    refine le_trans ?_ ξ
    rw [Ĭ, Ĥ, show -3 * (r : ℝ) ^ 2 = -(3 * (r : ℝ) ^ 2) by ring, exp_neg, Į,
      inv_le_inv₀ (ā _) (prod_pos λ s k ↦ by exact_mod_cast (ϱ (Ë k).1).pos)]
    exact l.trans y
  have ε : exp (-2 * (r : ℝ) * (4 * U + 10)) ≤ ∏ s ∈ ζ, ((s - ω s : ℕ) : ℝ) / s := by
    have η : ∀ s ∈ ζ, exp (-2 * ((r : ℝ) / s)) ≤ ((s - ω s : ℕ) : ℝ) / s := λ s k ↦ by
      have n := ϱ (Ë k).1
      have u : 2 * r ^ 2 < s := by have := (Ë k).2; omega
      have j : (0 : ℝ) < s := by exact_mod_cast n.pos
      have β : 1 - (r : ℝ) / s ≤ ((s - ω s : ℕ) : ℝ) / s := by
        rw [cast_sub (o s (Ë k).1).le, sub_div, div_self j.ne']
        linarith [Ý (by exact_mod_cast m s : (ω s : ℝ) ≤ r) j.le]
      have v : (r : ℝ) / s ≤ 1 / 2 := by
        rw [ö j]; have : 2 * (r : ℝ) ^ 2 ≤ s := by exact_mod_cast u.le
        have : (16 : ℝ) ≤ r := (by exact_mod_cast d); nlinarith
      exact (Ţ (by positivity) v).trans β
    have κ : ∑ s ∈ ζ, (1 : ℝ) / s ≤ 4 * U + 10 :=
      (Ú (λ s k ↦ Ö ⟨c s (Ë k).1, ϱ (Ë k).1⟩)
        λ _ _ _ ↦ by positivity).trans (ō g b)
    refine (ð (show -2 * (r : ℝ) * (4 * U + 10) ≤ -2 * (r : ℝ) * ∑ s ∈ ζ, (1 : ℝ) / s by nlinarith [Nat.cast_nonneg (α := ℝ) r])).trans ?_
    rw [Ē, exp_sum]; exact è (λ _ _ ↦ (ā _).le) λ s k ↦ by
      rw [show -2 * (r : ℝ) * ((1 : ℝ) / s) = -2 * ((r : ℝ) / s) by ring]; exact η s k
  rw [show -3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) * (4 * U + 10) = (-3 * (r : ℝ) ^ 2) + (-2 * (r : ℝ) * (4 * U + 10)) by ring, ı]
  exact é p ε (ā _).le (æ λ _ _ ↦ by positivity)
lemma Ἃ {r K x R : ℕ} {c L U : ℝ} {g : ℝ → ℝ}
    (δ : 6 ≤ x) (e : ∀ p : ℕ, p.Prime → p ≤ x → p ∣ K)
    (z : 0 < c) (o : R = ⌊exp ((r : ℝ) * c)⌋₊) (j : (r : ℝ) * c = L / 10)
    (s : U = log L) (β : 1000 ≤ L) (v : (R : ℝ) + 3 ≤ exp L)
    (γ : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (α : 16 * U ^ 2 + 8 ≤ L / 2) (l : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i, g (log (d i) / c)
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦
      (Θ (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / (∏ i, w i).totient
    let V := 4 * U + 10
    (∀ d ∈ D, |lam d| ≤ exp (2 * V + (r : ℝ) * U)) ∧
    ∑ d ∈ D, |lam d| ≤ (R : ℝ) * exp (2 * V + 2 * (r : ℝ) * U) := by
  intro D y lam V
  set ε := (Icc 1 R).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
  set θ := ∑ n ∈ ε, (1 : ℝ) / n.totient
  have η : θ ≤ L := by
    let χ : ℝ := (r : ℝ) + 1
    let ζ : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) χ) (λ _ ↦ (1 : ℝ))
    have ξ : 0 < χ := by positivity
    have υ : ∀ u, 0 ≤ ζ u ∧ ζ u ≤ 1 := λ u ↦ by dsimp only [ζ, Set.indicator]; split_ifs <;> norm_num
    have A : Ĉ ζ (Č 0) := λ a ha b hb a3 ↦ by
      dsimp only [ζ, Set.indicator, Set.mem_Ico]; by_cases h : b < χ
      · rw [ite_eq_left ⟨hb, h⟩, ite_eq_left ⟨ha, a3.trans_lt h⟩]
      · rw [ite_eq_right λ h' ↦ h h'.2]; split_ifs <;> norm_num
    have ω : ∀ u, u < 0 ∨ χ ≤ u → ζ u = 0 := λ u hu ↦ by
      dsimp only [ζ, Set.indicator, Set.mem_Ico]; rw [ite_eq_right]; rintro ⟨_, _⟩; rcases hu with _ | _ <;> linarith
    have h0 : ∫ u : ℝ, ζ u = χ := by
      dsimp only [ζ]; rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
        Ķ, Ğ, Real.volume_real_Ico_of_le ξ.le, sub_zero]
    have a2 := (ť (by omega) z ξ e (h := ζ)
      (measurable_const.indicator measurableSet_Ico) υ A ω).2 0
    simp only [į, Ġ, Ę, Ğ, ĝ, h0] at a2
    have h8 : ε ⊆ (Icc 1 ⌊exp (χ * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K) := λ n hn ↦ by
      obtain ⟨ψ, h2⟩ := Ë hn
      exact Ì ⟨Î ⟨(Í ψ).1, (Í ψ).2.trans
        (o ▸ Nat.floor_mono (ð (by dsimp only [χ]; nlinarith)))⟩, h2⟩
    have h7 : θ ≤ ∑ n ∈ (Icc 1 ⌊exp (χ * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K), ζ (log n / c) / n.totient := by
      dsimp only [θ]
      rw [á rfl λ (n : ℕ) hn ↦ show (1 : ℝ) / n.totient = ζ (log n / c) / n.totient by
        have ψ := Í (Ë hn).1
        have O : log (n : ℝ) / c < χ := by
          have : log (n : ℝ) / c ≤ r := (ö z).mpr ((log_le_iff_le_exp (by exact_mod_cast ψ.1)).mpr
            ((by exact_mod_cast ψ.2 : (n : ℝ) ≤ R).trans (o ▸ ď (exp_nonneg _))))
          dsimp only [χ]; linarith
        dsimp only [ζ, Set.indicator, Set.mem_Ico]; rw [ite_eq_left ⟨ã (ò (by exact_mod_cast ψ.1)) z.le, O⟩]]
      exact Ú h8 λ _ _ _ ↦ ã (υ _).1 (Á _)
    have a4 : (K.totient : ℝ) / K ≤ 1 := by
      by_cases hK0 : K = 0; · simp [hK0]
      · rw [ø (by exact_mod_cast ϰ hK0)]; exact_mod_cast totient_le K
    have a5 : 1 + 2 / (x : ℝ) ≤ 2 := by
      have : (2 : ℝ) / x ≤ 1 := (ø (by exact_mod_cast (by omega : 0 < x))).mpr (by exact_mod_cast (by omega : 2 ≤ x))
      linarith
    have k3 : c * χ ≤ L / 5 := by
      have k7 : (1 : ℝ) ≤ r := by
        by_contra O; push Not at O
        have k8 : r = 0 := Nat.lt_one_iff.mp (by exact_mod_cast O)
        rw [k8] at j; simp at j; linarith
      have : c ≤ L / 10 := by linarith [le_mul_of_one_le_left z.le k7]
      dsimp only [χ]; nlinarith
    have a1 : (1 + 2 / (x : ℝ)) * ((K.totient : ℝ) / K) * c * χ ≤ L / 2 := by
      have ζ : ((K.totient : ℝ) / K) * (c * χ) ≤ L / 5 := by simpa using é a4 k3 (by positivity) (by positivity)
      have := é a5 ζ (by positivity) (by positivity); linarith
    linarith
  have φ : θ ^ r ≤ exp ((r : ℝ) * U) := by
    rw [İ, s, exp_log (by linarith)]
    exact ê (å λ _ _ ↦ by positivity) η r
  have σ : ∑ t ∈ Æ (λ _ : Ψ r ↦ ε), ∏ i : Ψ r, (1 : ℝ) / (t i).totient = θ ^ r := by
    rw [← prod_univ_sum (t := λ _ : Ψ r ↦ ε) (f := λ _ n ↦ (1 : ℝ) / n.totient), ģ, Ě, Ç]
  have κ : ∀ d ∈ D, |lam d| ≤ exp (2 * V + (r : ℝ) * U) := λ d hd ↦ by
    obtain ⟨ρ, G, _, ν⟩ := ļ hd
    set m := ∏ i, d i
    set F := D.filter (λ w ↦ ∀ i, d i ∣ w i)
    have k5 : |(Θ m : ℝ)| ≤ 1 := by rw [Γ G]; push_cast; simp
    have ι : 0 ≤ ∑ w ∈ F, y w / (∏ i, w i).totient := å λ _ _ ↦ ã (æ λ _ _ ↦ (l _).1) (Á _)
    have N : (m : ℝ) / m.totient ≤ exp (2 * V) := by
      have τ : 0 < m := prod_pos λ i _ ↦ ρ i
      have Z : (m : ℝ) / m.totient = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        have hq := Ć (λ q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
        push_cast at hq; rw [hq, div_mul_eq_div_div, div_self (by exact_mod_cast τ.ne'), Į, ← Ī]
        refine â rfl λ p S ↦ ?_
        have k0 : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ S).two_le
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [Z]
      have C : m.primeFactors ⊆ ϑ R := λ p S ↦
        Ö ⟨(Â τ (ϖ S)).trans ν, ϱ S⟩
      have k9 : ∀ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ exp (2 * ((1 : ℝ) / p)) := λ p S ↦ by
        have k0 : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ S).two_le
        have ζ : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 * ((1 : ℝ) / p) := by
          rw [ö (by linarith)]
          have : (2 : ℝ) / p ≤ 1 := (ø (by linarith)).mpr k0
          have : (1 + 2 * ((1 : ℝ) / p)) * ((p : ℝ) - 1) = p + 1 - 2 / p := by field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          linarith
        exact ζ.trans (by linarith [ó (2 * ((1 : ℝ) / p))])
      have k4 : ∑ p ∈ m.primeFactors, (1 : ℝ) / p ≤ V :=
        (Ú C λ _ _ _ ↦ by positivity).trans (ō s v)
      refine (è (λ p S ↦ by have : (2 : ℝ) ≤ p := (by exact_mod_cast (ϱ S).two_le); exact ã (by linarith) (by linarith)) k9).trans ?_
      rw [← exp_sum, ← Ē]; exact ð (by linarith)
    have J : ∑ w ∈ F, y w / (∏ i, w i).totient ≤ ((1 : ℝ) / m.totient) * θ ^ r := by
      have X : ∀ w ∈ F, y w / (∏ i, w i).totient ≤ ((1 : ℝ) / m.totient) * ∏ i : Ψ r, (1 : ℝ) / (w i / d i).totient := λ w hw ↦ by
        obtain ⟨W, E⟩ := Ë hw; obtain ⟨_, B, _, _⟩ := ļ W
        have Q : ∏ i, w i = m * ∏ i, (w i / d i) := by
          rw [← ī]; exact â rfl λ i _ ↦ (ë (E i)).symm
        have h9 := ϕ (Q ▸ B)
        rw [Q, totient_mul h9.1, ń Nat.totient totient_one (λ _ _ ↦ totient_mul) univ _ h9.2.2,
          ė, Ė, Ĭ, Ĥ, ← mul_div_mul_comm, ĝ]
        exact Ý (prod_le_one₀ (λ _ _ ↦ (l _).1) (λ _ _ ↦ (l _).2)) (by positivity)
      have k1 : ĉ (λ (w : Ψ r → ℕ) i ↦ w i / d i) (F : Set (Ψ r → ℕ)) := λ w₁ h₁ w₂ h₂ k2 ↦ funext λ i ↦ by
        dsimp only at k2
        rw [← ë ((Ë (mem_coe.mp h₁)).2 i), ← ë ((Ë (mem_coe.mp h₂)).2 i), congrFun k2 i]
      have Y : F.image (λ w i ↦ w i / d i) ⊆ Æ (λ _ : Ψ r ↦ ε) := λ t ht ↦ by
        obtain ⟨w, hw, rfl⟩ := mem_image.mp ht; obtain ⟨W, E⟩ := Ë hw
        obtain ⟨h5, B, T, h6⟩ := ļ W
        exact Ê λ i ↦ Ì ⟨Î ⟨div_pos (Â (h5 i) (E i)) (ρ i),
          (À _ _).trans ((Â (prod_pos λ k _ ↦ h5 k) (à w (ß i))).trans h6)⟩,
          B.squarefree_of_dvd ((Ă (E i)).trans (à w (ß i))),
          T.coprime_dvd_left ((Ă (E i)).trans (à w (ß i)))⟩
      refine (ç X).trans ((mul_sum _ _ _).symm.trans_le ?_)
      rw [← σ, ← sum_image (f := λ t : Ψ r → ℕ ↦ ∏ i : Ψ r, (1 : ℝ) / (t i).totient) k1]
      exact Ü (Ú Y λ _ _ _ ↦ æ λ _ _ ↦ by positivity) (by positivity)
    dsimp only [lam]; rw [Ħ, Ħ, abs_of_nonneg (a := (m : ℝ)) (Á m), ÿ ι]
    have ζ := é ((Û k5 (Á m)).trans_eq (one_mul _)) J ι (Á _)
    rw [show (m : ℝ) * (((1 : ℝ) / m.totient) * θ ^ r) = ((m : ℝ) / m.totient) * θ ^ r by ring] at ζ
    exact ζ.trans ((é N φ (by positivity) (ā _).le).trans_eq (exp_add _ _).symm)
  have H : (D.card : ℝ) ≤ (R : ℝ) * exp ((r : ℝ) * U) := by
    have ζ : (D.card : ℝ) ≤ (R : ℝ) * ∑ d ∈ D, (1 : ℝ) / (∏ i, d i).totient := by
      rw [Ē, show (D.card : ℝ) = ∑ _d ∈ D, (1 : ℝ) by simp]
      refine ç λ d hd ↦ ?_
      obtain ⟨ρ, _, _, ν⟩ := ļ hd
      rw [mul_one_div, one_le_div (by exact_mod_cast ă (prod_pos λ i _ ↦ ρ i))]
      exact_mod_cast (totient_le _).trans ν
    have P : D ⊆ Æ (λ _ : Ψ r ↦ ε) := λ d hd ↦ by
      obtain ⟨ρ, G, h3, ν⟩ := ļ hd
      exact Ê λ i ↦ Ì ⟨Î ⟨ρ i,
        (Â (prod_pos λ k _ ↦ ρ k) (à d (ß i))).trans ν⟩,
        G.squarefree_of_dvd (à d (ß i)), h3.coprime_dvd_left (à d (ß i))⟩
    have M : ∑ d ∈ D, (1 : ℝ) / (∏ i, d i).totient ≤ θ ^ r := by
      rw [á rfl λ d hd ↦ show (1 : ℝ) / (∏ i, d i).totient = ∏ i : Ψ r, (1 : ℝ) / (d i).totient by
        rw [ń Nat.totient totient_one (λ _ _ ↦ totient_mul) univ d (ļ hd).2.1,
          Ė, Ĭ, prod_const_one], ← σ]
      exact Ú P λ _ _ _ ↦ æ λ _ _ ↦ by positivity
    exact ζ.trans (Ü (M.trans φ) (Á R))
  refine ⟨κ, ((ç κ).trans_eq (by rw [ĥ, Ĝ])).trans ?_⟩
  exact (Û H (ā _).le).trans_eq (by rw [Ĩ, ← ı]; congr 2; ring)
lemma ἅ (c b C a : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      let X : ℝ := x; let L := log X; let U := log L; let s := L ^ (1 / 100 : ℝ)
      1000 ≤ L ∧ 10 ≤ U ∧ 1 ≤ log U ∧ U ≤ s ∧ 10 ^ 6 ≤ s ∧ 100 / c ≤ s ∧ 1000 / b ≤ s ∧ 100 * C ≤ s ∧ 10000 / a ≤ s := by
  have d : Tendsto (λ x : ℕ ↦ log (x : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have f := d.eventually (eventually_ge_atTop (1000 : ℝ))
  have e := (tendsto_log_atTop.comp d).eventually (eventually_ge_atTop (10 : ℝ))
  have j := (tendsto_log_atTop.comp (tendsto_log_atTop.comp d)).eventually (eventually_ge_atTop (1 : ℝ))
  have h : ∀ᶠ x : ℕ in atTop, log (log (x : ℝ)) ≤ (log (x : ℝ)) ^ (1 / 100 : ℝ) := by
    filter_upwards [d.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound one_pos), f, e] with x hbx hx1 hx2
    dsimp only [Function.comp] at hx2
    rwa [norm_eq_abs, norm_eq_abs, ĝ, ÿ (by linarith), ÿ (rpow_nonneg (by linarith) _)] at hbx
  have g := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp d).eventually
    (eventually_ge_atTop (max (10 ^ 6) (max (100 / c) (max (1000 / b) (max (100 * C) (10000 / a))))))
  filter_upwards [f, e, j, h, g] with x hx1 hx2 hx3 hx4 hx5
  simp only [max_le_iff] at hx5
  exact ⟨hx1, hx2, hx3, hx4, hx5.1, hx5.2.1, hx5.2.2.1, hx5.2.2.2.1, hx5.2.2.2.2⟩
lemma ἐ {r K j : ℕ} {c s U γ α : ℝ} {g : ℝ → ℝ}
    (θ : 16 ≤ r) (κ : 6 ≤ j) (h : ∀ p : ℕ, p.Prime → p ≤ j → p ∣ K)
    (o : 0 < c) (ι : 10 ≤ U) (η : U ≤ s) (d : 10 ^ 6 ≤ s)
    (β : (r : ℝ) ≤ s ^ 20) (x : (1 / 2 : ℝ) * s ^ 45 ≤ j)
    (ζ : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (q : s ^ 35 / 20 ≤ ((K.totient : ℝ) / K) * c)
    (k : Measurable g) (w : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (l : Ĉ g (Č 0)) (e : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0)
    (y : γ = ∫ u : ℝ, (g u) ^ 2) (z : α = ∫ u : ℝ, g u)
    (t : 1 / (32 * s) ≤ γ) (v : 1 / s ≤ α)
    (ε : ∫ u : ℝ, u * (g u) ^ 2 ≤ (1 / 4 : ℝ) * γ)
    (δ : ∫ u : ℝ, u ^ 2 * (g u) ^ 2 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ) :
    let U_1d := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U_1d, (g (log n / c)) ^ 2 / n.totient
    let S1 := ∑ n ∈ U_1d, g (log n / c) / n.totient
    let main2 := ((K.totient : ℝ) / K) * c * γ
    let main1 := ((K.totient : ℝ) / K) * c * α
    |S2 - main2| ≤ (1 / s ^ 20) * main2 ∧ |S1 - main1| ≤ (1 / s ^ 20) * main1 ∧
    1 ≤ S2 ∧ 0 < S1 ∧
    (∑ n ∈ U_1d, (log n / c) * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 1 / 3 ∧
    (∑ n ∈ U_1d, (log n / c) ^ 2 * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
  intro U_1d S2 S1 main2 main1
  have M : 0 < s := by linarith
  have D : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have φ : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set χ : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
  have σ : 0 < χ := rpow_pos_of_pos D _
  have E : χ ≤ s ^ 5 :=
    (rpow_le_rpow D.le β (by norm_num)).trans_eq (by rw [← ķ, ← rpow_mul M.le]; norm_num)
  have ν : s ^ 34 / 640 ≤ main2 :=
    (show s ^ 34 / 640 = s ^ 35 / 20 * (1 / (32 * s)) by field_simp; ring).trans_le (é q t (by positivity) (by positivity))
  have ρ : s ^ 34 / 20 ≤ main1 :=
    (show s ^ 34 / 20 = s ^ 35 / 20 * (1 / s) by field_simp).trans_le (é q v (by positivity) (by positivity))
  have ξ : 0 < main2 := lt_of_lt_of_le (by positivity) ν
  have ψ : 0 < main1 := lt_of_lt_of_le (by positivity) ρ
  have h3 := ť (by omega) o σ h k w l e
  have O := ť (by omega) o σ h (k.pow_const 2)
    (λ u ↦ ⟨í _, by nlinarith [w u]⟩)
    (λ a ha b hb h8 ↦ ê (w _).1 (l ha hb h8) 2)
    (λ u hu ↦ by rw [e u hu]; norm_num)
  set J := 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1)
  have h9 : 0 ≤ J := by
    dsimp only [J]; linarith [sum_nonneg (s := K.primeFactors) (f := λ p : ℕ ↦ log (p : ℝ) / ((p : ℝ) - 1)) λ p hp ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ hp).two_le
      exact ã (ò (by linarith)) (by linarith)]
  have V : 4 * J ≤ 20 * s ^ 2 := by nlinarith [ê (by linarith) η 2]
  have k5 : 2 / (j : ℝ) ≤ 1 / (2 * s ^ 20) := by
    rw [ô φ (by positivity)]; linarith [Ŗ d (by norm_num : (8 : ℝ) ≤ 10 ^ 6) (show 20 + 1 ≤ 45 by omega)]
  have υ : ∀ {S m : ℝ}, s ^ 34 / 640 ≤ m → m - 2 ≤ S → S ≤ (1 + 2 / (j : ℝ)) * m + 4 * J → |S - m| ≤ (1 / s ^ 20) * m := by
    intro S m hm C F
    have N : 0 < m := lt_of_lt_of_le (by positivity) hm
    have h0 : 20 * s ^ 2 ≤ (1 / (2 * s ^ 20)) * m := by
      refine le_trans ?_ (Ü hm (by positivity))
      rw [show (1 / (2 * s ^ 20)) * (s ^ 34 / 640) = s ^ 14 / 1280 by field_simp; ring]
      linarith [Ŗ d (by norm_num : (25600 : ℝ) ≤ 10 ^ 6) (show 2 + 1 ≤ 14 by omega)]
    have X := Û k5 N.le
    have k4 : (2 : ℝ) ≤ 20 * s ^ 2 := by nlinarith only [d]
    rw [abs_le]; constructor
    · linarith only [C, h0, k4, show (1 / s ^ 20) * m = 2 * ((1 / (2 * s ^ 20)) * m) by ring]
    · linarith only [F, V, h0, X, show (1 + 2 / (j : ℝ)) * m = m + (2 / (j : ℝ)) * m by ring,
        show (1 / (2 * s ^ 20)) * m + (1 / (2 * s ^ 20)) * m = (1 / s ^ 20) * m by ring]
  have ω : |S2 - main2| ≤ (1 / s ^ 20) * main2 := by
    have C := O.1; have F := O.2 0; simp only [į, Ġ, Ę, Ğ, ĝ, ← y] at C F
    exact υ ν C (by linarith [show (1 + 2 / (j : ℝ)) * ((K.totient : ℝ) / K) * c * γ = (1 + 2 / (j : ℝ)) * main2 by dsimp only [main2]; ring])
  have B : |S1 - main1| ≤ (1 / s ^ 20) * main1 := by
    have C := h3.1; have F := h3.2 0; simp only [į, Ġ, Ę, Ğ, ĝ, ← z] at C F
    exact υ (by linarith [ρ, show (0 : ℝ) ≤ s ^ 34 by positivity]) C
      (by linarith [show (1 + 2 / (j : ℝ)) * ((K.totient : ℝ) / K) * c * α = (1 + 2 / (j : ℝ)) * main1 by dsimp only [main1]; ring])
  have τ : 1 / s ^ 20 ≤ 1 / 10 := by
    rw [ô (by positivity) (by norm_num)]; linarith [ŝ d (show 1 ≤ 20 by omega)]
  have A : (9 / 10 : ℝ) * main2 ≤ S2 := by linarith [(abs_le.mp ω).1, Û τ ξ.le]
  have G : (1 : ℝ) ≤ S2 := by linarith [ŝ d (show 1 ≤ 34 by omega)]
  have H : 0 < S1 := by linarith [(abs_le.mp B).1, Û τ ψ.le]
  have P : (∑ n ∈ U_1d, (log n / c) * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 1 / 3 := by
    rw [ö (by linarith)]; have T := O.2 1; simp only [pow_one] at T; push_cast at T
    have k1 : 4 * χ * J ≤ 20 * s ^ 7 := by
      have := é E V (by positivity) (by positivity); linarith only [this, show 4 * χ * J = χ * (4 * J) by ring, show s ^ 5 * (20 * s ^ 2) = 20 * s ^ 7 by ring]
    have k3 : 1 + 2 * ((1 : ℝ) + 1) / j ≤ 11 / 10 := by
      have : 4 / (j : ℝ) ≤ 1 / 10 := by rw [ô φ (by norm_num)]; linarith only [x, d, ŝ d (show 1 ≤ 45 by omega)]
      linarith only [this]
    have Z : 0 ≤ ∫ u : ℝ, u * (g u) ^ 2 := MeasureTheory.integral_nonneg λ u ↦ by
      by_cases hu : u < 0; · simp [e u (Or.inl hu)]
      · push Not at hu; positivity
    have R : (1 + 2 * ((1 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2) ≤ (11 / 40 : ℝ) * main2 := by
      have h1 : ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4 : ℝ) * main2 := by
        have := Ü ε (by positivity : 0 ≤ ((K.totient : ℝ) / K) * c); dsimp only [main2]; linarith only [this]
      have := é k3 h1 (by positivity) (by norm_num)
      linarith only [this, show (1 + 2 * ((1 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2) =
        (1 + 2 * ((1 : ℝ) + 1) / j) * (((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2)) by ring]
    have Q : 20 * s ^ 7 ≤ (1 / 100 : ℝ) * main2 :=
      (by linarith only [Ŗ d (by norm_num : (2000 : ℝ) ≤ 10 ^ 6) (show 7 + 1 ≤ 33 by omega), Ŗ d (by norm_num : (640 : ℝ) ≤ 10 ^ 6) (show 33 + 1 ≤ 34 by omega)] : 20 * s ^ 7 ≤ (1 / 100 : ℝ) * (s ^ 34 / 640)).trans
        (Ü ν (by norm_num))
    linarith only [T, R, Q, k1, A, ξ]
  have L : (∑ n ∈ U_1d, (log n / c) ^ 2 * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
    rw [ö (by linarith)]; have Y := O.2 2; push_cast at Y
    have k0 : 4 * χ ^ 2 * J ≤ 20 * s ^ 12 := by
      have := é ((ê σ.le E 2).trans_eq (by ring) : χ ^ 2 ≤ s ^ 10) V (by positivity) (by positivity)
      linarith only [this, show 4 * χ ^ 2 * J = χ ^ 2 * (4 * J) by ring, show s ^ 10 * (20 * s ^ 2) = 20 * s ^ 12 by ring]
    have k2 : 1 + 2 * ((2 : ℝ) + 1) / j ≤ 3 / 2 := by
      have : 6 / (j : ℝ) ≤ 1 / 2 := by rw [ô φ (by norm_num)]; linarith only [x, d, ŝ d (show 1 ≤ 45 by omega)]
      linarith only [this]
    have W : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := one_le_rpow (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)
    have R : (1 + 2 * ((2 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (3 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
      have h1 : ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
        have := Ü δ (by positivity : 0 ≤ ((K.totient : ℝ) / K) * c); dsimp only [main2]; linarith only [this]
      have := é k2 h1 (ä (by positivity) (MeasureTheory.integral_nonneg λ _ ↦ by positivity)) (by norm_num)
      linarith only [this, show (1 + 2 * ((2 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) =
        (1 + 2 * ((2 : ℝ) + 1) / j) * (((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2)) by ring]
    have Q : 20 * s ^ 12 ≤ (1 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
      have h1 : 20 * s ^ 12 ≤ (1 / 10 : ℝ) * (s ^ 34 / 640) := by
        linarith only [Ŗ d (by norm_num : (128000 : ℝ) ≤ 10 ^ 6) (show 12 + 1 ≤ 34 by omega)]
      have h2 := Û (Ü W (by norm_num : (0 : ℝ) ≤ 1 / 10)) ξ.le
      linarith only [h1, h2, ν]
    have h4 : (18 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) * S2 := by
      have := Ü A (by positivity : 0 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ))
      linarith only [this, show 2 * (r : ℝ) ^ (1 / 2 : ℝ) * ((9 / 10 : ℝ) * main2) = (18 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 by ring]
    have h7 : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by positivity
    linarith only [Y, R, Q, k0, h4, h7]
  exact ⟨ω, B, G, H, P, L⟩
lemma ἑ {r R W e : ℕ} {X L U y s w A q h a : ℝ}
    (p : 0 < L) (o : 0 < X) (g : X = exp L) (b : L = s ^ 100)
    (z : 10 ≤ U) (v : U ≤ s) (d : 10 ^ 6 ≤ s)
    (t : (r : ℝ) ≤ s ^ 20) (k : (R : ℝ) ≤ exp (L / 10)) (u : (W : ℝ) ≤ exp (2 * s ^ 45))
    (f : X ≤ y) (n : A = ((e : ℝ) / W) * w ^ r) (m : exp (-4 * s ^ 40) ≤ A)
    (c : 0 ≤ a) (j : a ≤ (R : ℝ) * exp (2 * (4 * U + 10) + 2 * (r : ℝ) * U))
    (l : |q - w ^ r| ≤ (1 / (8 * U ^ 4)) * w ^ r)
    (x : |h - ((e : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * q| ≤ (W : ℝ) * a ^ 2) :
    ((R : ℝ) * exp (2 * (4 * U + 10) + (r : ℝ) * U)) ^ 2 ≤ X ^ (1 / 4 : ℝ) ∧
    |h - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A) := by
  set V := 4 * U + 10
  have β : 0 < A := lt_of_lt_of_le (ā _) m
  have α : 0 < y := lt_of_lt_of_le o f
  have ω : V ≤ 5 * s := by dsimp only [V]; linarith
  have φ : (r : ℝ) * U ≤ s ^ 21 := by
    have := é t v (by linarith) (by positivity); linarith [show s ^ 20 * s = s ^ 21 by ring]
  constructor
  · rw [g, ← exp_mul]
    have ρ : (R : ℝ) * exp (2 * V + (r : ℝ) * U) ≤ exp (L / 10 + 2 * V + (r : ℝ) * U) :=
      (Û k (ā _).le).trans_eq (by rw [← ı]; congr 1; ring)
    refine (ê (by positivity) ρ 2).trans ((exp_nat_mul _ 2).symm.trans_le (ð ?_))
    rw [b]; linarith [Ŗ d (by norm_num : (500 : ℝ) ≤ 10 ^ 6) (show 99 + 1 ≤ 100 by omega),
      spow' d (show 21 ≤ 99 by omega), ŝ d (show 1 ≤ 99 by omega)]
  · set γ : ℝ := 2 * (⌊y⌋₊ : ℝ) + 1
    have θ : (W : ℝ) * a ^ 2 ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
      have ι : (W : ℝ) * a ^ 2 ≤ exp (L / 4) := by
        have ν : a ^ 2 ≤ exp (2 * (L / 10 + 2 * V + 2 * (r : ℝ) * U)) :=
          (ê c (j.trans ((Û k (ā _).le).trans_eq
            (by rw [← ı]; congr 1; ring))) 2).trans_eq (exp_nat_mul _ 2).symm
        refine (é u ν (í _) (ā _).le).trans ((exp_add _ _).symm.trans_le (ð ?_))
        rw [b]; linarith [Ŗ d (by norm_num : (1000 : ℝ) ≤ 10 ^ 6) (show 45 + 1 ≤ 100 by omega),
          spow' d (show 21 ≤ 45 by omega), ŝ d (show 1 ≤ 45 by omega)]
      have σ : 4 * U ^ 4 ≤ exp (s ^ 40) := by
        have := ê (by linarith) v 4
        linarith [ó (s ^ 40), Ŗ d (by norm_num : (4 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 40 by omega)]
      have η : exp (-s ^ 40) ≤ 1 / (4 * U ^ 4) := by rw [exp_neg, Į]; exact inv_anti₀ (by positivity) σ
      have κ : exp (L - 4 * s ^ 40) ≤ 2 * y * A := by
        have υ := é f m (ā _).le (by linarith)
        rw [g, ← ı, show L + -4 * s ^ 40 = L - 4 * s ^ 40 by ring] at υ; linarith [mul_pos α β]
      refine ι.trans (le_trans ?_ (é η κ (ā _).le (by positivity)))
      rw [← ı]; refine ð ?_; rw [b]
      linarith [Ŗ d (by norm_num : (100 : ℝ) ≤ 10 ^ 6) (show 40 + 1 ≤ 100 by omega)]
    have ζ : |((e : ℝ) / W) * γ * q - 2 * y * A| ≤ (3 / (4 * U ^ 4)) * (2 * y * A) := by
      have ξ : |γ - 2 * y| ≤ 2 := abs_le.mpr ⟨by dsimp only [γ]; linarith [Nat.lt_floor_add_one y], by dsimp only [γ]; linarith [ď α.le]⟩
      have τ : (2 : ℝ) ≤ (1 / (8 * U ^ 4)) * (2 * y) := by
        have B := ê (by linarith) v 4
        have υ : 8 * U ^ 4 ≤ y := by
          linarith [ó L, g, Ŗ d (by norm_num : (8 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 100 by omega)]
        rw [show (1 / (8 * U ^ 4)) * (2 * y) = 2 * (y / (8 * U ^ 4)) by ring]
        linarith [(one_le_div (by positivity)).mpr υ]
      have δ : γ ≤ 2 * (2 * y) := by dsimp only [γ]; linarith [ď α.le, one_le_exp p.le]
      rw [show ((e : ℝ) / W) * γ * q - 2 * y * A = ((e : ℝ) / W) * γ * (q - w ^ r) + (γ - 2 * y) * A by rw [n]; ring]
      have ψ : |((e : ℝ) / W) * γ * (q - w ^ r)| ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
        rw [Ħ, Ħ, ÿ (by positivity), ÿ (by positivity)]
        exact (é (Ü δ (by positivity)) l (ï _) (by positivity)).trans_eq (by rw [n]; ring)
      have χ : |(γ - 2 * y) * A| ≤ (1 / (8 * U ^ 4)) * (2 * y * A) := by
        rw [Ħ, ÿ β.le]; exact (Û (ξ.trans τ) β.le).trans_eq (by ring)
      have ε := Ā (((e : ℝ) / W) * γ * (q - w ^ r)) ((γ - 2 * y) * A)
      have C : (1 / (4 * U ^ 4) + 1 / (8 * U ^ 4)) * (2 * y * A) ≤ (3 / (4 * U ^ 4)) * (2 * y * A) :=
        Û (by field_simp; norm_num) (by positivity)
      linarith
    have ε := Ā (h - ((e : ℝ) / W) * γ * q) (((e : ℝ) / W) * γ * q - 2 * y * A)
    rw [Ĵ] at ε
    linarith [show (1 / (4 * U ^ 4)) * (2 * y * A) + (3 / (4 * U ^ 4)) * (2 * y * A) = (1 / U ^ 4) * (2 * y * A) by ring]
set_option maxHeartbeats 400000 in
lemma Ἀ {r W B p : ℕ}
    {m C l X L U s η γ α ρ θ h g A b d w q f : ℝ}
    (P : 16 ≤ r) (ζ : 1 ≤ W) (υ : (B : ℝ) ≠ 0)
    (β : ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) = ((W.totient : ℝ) / W) * ((B.totient : ℝ) / B))
    (y : (1 / 2 : ℝ) ≤ (B.totient : ℝ) / B)
    (O : 0 < m) (R : 0 < C) (σ : 0 < l)
    (u : 0 < X) (ν : L = s ^ 100) (Q : 10 ≤ U) (F : U ≤ s)
    (o : 10 ^ 6 ≤ s) (D : 1000 / m ≤ s) (N : 100 * C ≤ s) (ω : 10000 / l ≤ s)
    (z : (r : ℝ) ≤ s ^ 20) (τ : (W : ℝ) ≤ exp (2 * s ^ 45))
    (κ : (1 / 10 : ℝ) * X / L ≤ b) (ξ : (r : ℝ) * η = L / 10)
    (δ : 0 < γ) (ε : l * (U / 10) * γ ≤ α ^ 2)
    (k : h = ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) * η * α)
    (j : g = ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) * η * γ)
    (c : 0 < h) (e : 0 < g) (ι : 0 < ρ) (x : 0 < θ)
    (H : |ρ - h| ≤ (1 / s ^ 20) * h)
    (G : |θ - g| ≤ (1 / s ^ 20) * g)
    (χ : A = ((p : ℝ) / W) * θ ^ r) (φ : exp (-4 * s ^ 40) ≤ A)
    (v : |d - (r : ℝ) * (θ ^ (r - 1) * ρ ^ 2)| ≤ (1 / (8 * U ^ 4)) * ((r : ℝ) * (θ ^ (r - 1) * ρ ^ 2)))
    (ψ : f ≤ 4 * U + 10) (J : 0 ≤ q) (K : q ≤ C * X * exp (-m * s ^ 50))
    (M : |w - ((p : ℝ) / W.totient) * b * d| ≤
      (r : ℝ) * W * (exp (2 * (4 * U + 10) + (r : ℝ) * U)) ^ 2 *
        √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q)) :
    let M₂ := ((B.totient : ℝ) / B) * b * (L / 10) * (α ^ 2 / γ) * A
    |w - M₂| ≤ (1 / U ^ 4) * M₂ := by
  intro M₂
  set V := 4 * U + 10
  have h6 : 0 < s := by linarith
  have k8 : 0 < L := by rw [ν]; positivity
  have b8 : 0 < A := lt_of_lt_of_le (ā _) φ
  have b6 : 0 < b := lt_of_lt_of_le (by positivity) κ
  have k3 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have a4 : (W : ℝ) ≠ 0 := by exact_mod_cast (by omega : W ≠ 0)
  have k5 : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (ă ζ).ne'
  have a0 : 0 < α ^ 2 := lt_of_lt_of_le (by positivity) ε
  have T : 0 < M₂ := by dsimp only [M₂]; have : (0 : ℝ) < (B.totient : ℝ) / B := lt_of_lt_of_le (by norm_num) y; positivity
  let S : ℝ := ((p : ℝ) / W.totient) * b * ((r : ℝ) * (θ ^ (r - 1) * ρ ^ 2))
  let Z : ℝ := ρ / h; let ρ₂ : ℝ := θ / g
  have h4 : S = M₂ * (Z ^ 2 / ρ₂) := by
    have k6 : θ ^ (r - 1) = θ ^ r / θ := (eq_div_iff x.ne').mpr (by rw [← pow_succ, show r - 1 + 1 = r by omega])
    dsimp only [S, M₂, Z, ρ₂]; rw [χ, k, j, β, ← ξ, k6]
    have k4 : ((W.totient : ℝ) / W * ((B.totient : ℝ) / B) * η * α) ≠ 0 := by rw [← β, ← k]; exact c.ne'
    have c4 : ((W.totient : ℝ) / W * ((B.totient : ℝ) / B) * η * γ) ≠ 0 := by rw [← β, ← j]; exact e.ne'
    have c7 : (B.totient : ℝ) ≠ 0 := λ h0 ↦ k4 (by simp [h0])
    have c0 : η ≠ 0 := λ h0 ↦ k4 (by simp [h0])
    have c1 : α ≠ 0 := λ h0 ↦ k4 (by simp [h0])
    field_simp [a4, k5, υ, c7, c0, c1, x.ne', δ.ne', k4, c4]
  have c9 : 1 / s ^ 20 ≤ 1 / 10 := by rw [ô (by positivity) (by norm_num)]; linarith [ŝ o (show 1 ≤ 20 by omega)]
  have a5 : |Z - 1| ≤ 1 / s ^ 20 := by dsimp only [Z]; rwa [div_sub_one c.ne', ħ, abs_of_pos c, ö c]
  have b9 : |ρ₂ - 1| ≤ 1 / s ^ 20 := by dsimp only [ρ₂]; rwa [div_sub_one e.ne', ħ, abs_of_pos e, ö e]
  have h7 : |Z ^ 2 / ρ₂ - 1| ≤ 1 / (4 * U ^ 4) := by
    have h9 : (1 / 2 : ℝ) ≤ ρ₂ := by linarith [(abs_le.mp b9).1]
    have b5 : Z ≤ 2 := by linarith [(abs_le.mp a5).2]
    have b4 : 0 ≤ Z := ã ι.le c.le
    have a9 : |Z ^ 2 - ρ₂| ≤ 4 / s ^ 20 := by
      rw [show Z ^ 2 - ρ₂ = (Z - 1) * (Z + 1) - (ρ₂ - 1) by ring]
      have h2 := abs_sub ((Z - 1) * (Z + 1)) (ρ₂ - 1)
      rw [Ħ, abs_of_nonneg (a := Z + 1) (by linarith)] at h2
      linarith [é a5 (by linarith : Z + 1 ≤ 3) (by linarith) (by positivity), show (1 / s ^ 20) * 3 + 1 / s ^ 20 = 4 / s ^ 20 by ring]
    have b0 : |Z ^ 2 / ρ₂ - 1| ≤ 8 / s ^ 20 := by
      rw [div_sub_one (by linarith), ħ, abs_of_pos (a := ρ₂) (by linarith)]
      exact (div_le_div₀ (by positivity) a9 (by norm_num) h9).trans_eq (by ring)
    refine b0.trans ?_
    rw [ô (by positivity) (by positivity)]
    linarith [ê (by linarith) F 4, Ŗ o (by norm_num : (32 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 20 by omega)]
  have Y : |S - M₂| ≤ (1 / (4 * U ^ 4)) * M₂ := by
    rw [h4, show M₂ * (Z ^ 2 / ρ₂) - M₂ = M₂ * (Z ^ 2 / ρ₂ - 1) by ring, Ħ, abs_of_pos T, ĩ]
    exact Û h7 T.le
  have h3 : S ≤ 2 * M₂ := by
    have h2 : (1 / (4 * U ^ 4) : ℝ) ≤ 1 := (ø (by positivity)).mpr (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ U) (n := 4)])
    linarith [(abs_le.mp Y).2, Û h2 T.le]
  have b1 : |((p : ℝ) / W.totient) * b * d - S| ≤ (1 / (4 * U ^ 4)) * M₂ := by
    rw [show ((p : ℝ) / W.totient) * b * d - S =
      ((p : ℝ) / W.totient) * b * (d - (r : ℝ) * (θ ^ (r - 1) * ρ ^ 2)) by dsimp only [S]; ring,
      Ħ, ÿ (by positivity)]
    refine (Ü v (by positivity)).trans ?_
    rw [show ((p : ℝ) / W.totient) * b * ((1 / (8 * U ^ 4)) * ((r : ℝ) * (θ ^ (r - 1) * ρ ^ 2))) = (1 / (8 * U ^ 4)) * S by dsimp only [S]; ring]
    linarith [Ü h3 (by positivity : 0 ≤ 1 / (8 * U ^ 4)), show (1 / (8 * U ^ 4)) * (2 * M₂) = (1 / (4 * U ^ 4)) * M₂ by ring]
  have b7 : (r : ℝ) * W * (exp (2 * V + (r : ℝ) * U)) ^ 2 *
      √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q) ≤ (1 / (4 * U ^ 4)) * M₂ := by
    set E := s ^ 20 + 2 * s ^ 45 + 4 * V + 2 * (r : ℝ) * U + 9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50
    have a7 : (2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q ≤
        2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50)) := by
      gcongr; exact div_le_self (by positivity) (by exact_mod_cast ă ζ)
    have h8 : √(2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50))) =
        X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50) := by
      have a6 : 2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50)) =
          X ^ 2 * (2 * C) * (exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)) ^ 2 := by
        rw [← İ]; push_cast
        have h1 : exp (18 * (r : ℝ) ^ 2 * V) * exp (-m * s ^ 50) = exp (2 * (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)) := by
          rw [← ı]; congr 1; ring
        rw [show 2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50)) =
          X ^ 2 * (2 * C) * (exp (18 * (r : ℝ) ^ 2 * V) * exp (-m * s ^ 50)) by ring, h1]
      rw [a6, sqrt_mul (by positivity : 0 ≤ X ^ 2 * (2 * C)), sqrt_mul (í X), sqrt_sq u.le, sqrt_sq (ā _).le]
    have k2 : (r : ℝ) * W * (exp (2 * V + (r : ℝ) * U)) ^ 2 *
        √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q) ≤ X * √(2 * C) * exp E := by
      have h1 := Ü (sqrt_le_sqrt a7) (by positivity : 0 ≤ (r : ℝ) * W * (exp (2 * V + (r : ℝ) * U)) ^ 2)
      rw [h8] at h1
      have c2 : (r : ℝ) * W ≤ exp (s ^ 20 + 2 * s ^ 45) := by
        rw [ı]; exact é (z.trans (by linarith only [ó (s ^ 20)])) τ (Á W) (ā _).le
      refine h1.trans ?_
      rw [← İ]; push_cast
      have h2 := Û c2 (by positivity : 0 ≤ exp (2 * (2 * V + (r : ℝ) * U)) * (X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)))
      rw [mul_assoc ((r : ℝ) * W)]
      refine h2.trans_eq ?_
      rw [show exp (s ^ 20 + 2 * s ^ 45) * (exp (2 * (2 * V + (r : ℝ) * U)) * (X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50))) =
        X * √(2 * C) * (exp (s ^ 20 + 2 * s ^ 45) * exp (2 * (2 * V + (r : ℝ) * U)) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)) by ring,
        ← ı, ← ı]; exact Ć (λ t ↦ X * √(2 * C) * exp t) (by dsimp only [E]; ring)
    have k1 : X * √(2 * C) * exp E ≤ X * (l / (8000 * s ^ 3)) * exp (-4 * s ^ 40) := by
      have h1 : √(2 * C) ≤ (l / (8000 * s ^ 3)) * exp (s ^ 45) := by
        have a3 : √(2 * C) ≤ s := sqrt_le_iff.mpr ⟨h6.le, by nlinarith only [o, N]⟩
        have c8 : 8000 / l ≤ s := (Ý (by norm_num) σ.le).trans ω
        have hp := é a3 (Û c8 (by positivity : 0 ≤ s ^ 3)) (by positivity) h6.le
        have a8 : √(2 * C) * (8000 * s ^ 3 / l) ≤ exp (s ^ 45) := by
          linarith [hp, spow' o (show 5 ≤ 45 by omega), ó (s ^ 45),
            show √(2 * C) * (8000 * s ^ 3 / l) = √(2 * C) * ((8000 / l) * s ^ 3) by ring, show s * (s * s ^ 3) = s ^ 5 by ring]
        rw [ĸ, õ (by positivity)]
        have := Ü a8 σ.le
        rwa [show l * (√(2 * C) * (8000 * s ^ 3 / l)) = √(2 * C) * (8000 * s ^ 3) by field_simp [σ.ne']] at this
      have e1 : E + s ^ 45 ≤ -4 * s ^ 40 := by
        have c6 : V ≤ 5 * s := by dsimp only [V]; linarith
        have e3 : (r : ℝ) * U ≤ s ^ 21 := by linarith [é z F (by linarith) (by positivity), show s ^ 20 * s = s ^ 21 by ring]
        have c3 : (r : ℝ) ^ 2 ≤ s ^ 40 := by linarith [ê k3.le z 2, show (s ^ 20) ^ 2 = s ^ 40 by ring]
        have e0 : (r : ℝ) ^ 2 * V ≤ 5 * s ^ 41 := by linarith [é c3 c6 (by dsimp only [V]; linarith) (by positivity), show s ^ 40 * (5 * s) = 5 * s ^ 41 by ring]
        have e2 : 1000 ≤ m * s := by linarith only [(ö O).mp D, mul_comm s m]
        have e6 : 500 * s ^ 45 ≤ (m / 2) * s ^ 50 := by
          have := Û (by linarith : (500 : ℝ) ≤ (m / 2) * s) (by positivity : 0 ≤ s ^ 45)
          have := Ü (spow' o (show 46 ≤ 50 by omega)) (by positivity : 0 ≤ m / 2)
          linarith [show (m / 2) * s * s ^ 45 = (m / 2) * s ^ 46 by ring]
        dsimp only [E]
        linarith [spow' o (show 20 ≤ 45 by omega), spow' o (show 21 ≤ 45 by omega), spow' o (show 40 ≤ 45 by omega),
          spow' o (show 41 ≤ 45 by omega), ŝ o (show 1 ≤ 45 by omega)]
      refine (Û (Ü h1 u.le) (ā _).le).trans ?_
      rw [show X * (l / (8000 * s ^ 3) * exp (s ^ 45)) * exp E = X * (l / (8000 * s ^ 3)) * exp (E + s ^ 45) by rw [exp_add]; ring]
      gcongr
    have k0 : X * (l / (8000 * s ^ 3)) * exp (-4 * s ^ 40) ≤ (1 / (4 * U ^ 4)) * M₂ := by
      have e5 : X / 100 ≤ b * (L / 10) := by
        have := Û κ (by positivity : 0 ≤ L / 10)
        rwa [show (1 / 10 : ℝ) * X / L * (L / 10) = X / 100 by field_simp [k8.ne']; ring] at this
      have c5 : l / (8000 * s ^ 3) ≤ (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (l * (U / 10))) / 100 := by
        rw [show (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (l * (U / 10))) / 100 = l / (8000 * U ^ 3) by field_simp [show U ≠ 0 by linarith]; ring]
        gcongr
      have k7 : (1 / 2 : ℝ) * b * (L / 10) * (l * (U / 10)) * A ≤ M₂ := by
        dsimp only [M₂]; gcongr; exact (õ δ).mpr ε
      have h1 := Û (Ü c5 u.le) (ā (-4 * s ^ 40)).le
      rw [show X * ((1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (l * (U / 10))) / 100) * exp (-4 * s ^ 40) =
        (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (X / 100) * (l * (U / 10)) * exp (-4 * s ^ 40)) by ring] at h1
      refine h1.trans (le_trans ?_ (Ü k7 (by positivity)))
      rw [show (1 / 2 : ℝ) * b * (L / 10) * (l * (U / 10)) * A = (1 / 2 : ℝ) * (b * (L / 10)) * (l * (U / 10)) * A by ring]
      gcongr
    exact (k2.trans k1).trans k0
  have a2 := Ā (w - ((p : ℝ) / W.totient) * b * d) (((p : ℝ) / W.totient) * b * d - M₂)
  have a1 := Ā (((p : ℝ) / W.totient) * b * d - S) (S - M₂)
  rw [Ĵ] at a2 a1
  have e7 : (3 / (4 * U ^ 4)) * M₂ ≤ (1 / U ^ 4) * M₂ := Û (by field_simp; norm_num) T.le
  linarith [show (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ = (3 / (4 * U ^ 4)) * M₂ by ring]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem h4 :
    ∀ c c₁ c₂ C d₁ : ℝ, 0 < c → 0 < c₁ → 0 < c₂ → 0 < C → 0 < d₁ →
      ∀ᶠ x : ℕ in Filter.atTop,
        let X : ℝ := x
        let L := Real.log X
        let U := Real.log L
        let y := c * X * L * Real.log U / U
        let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
        let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
        let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
        let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
        (1 / 10 : ℝ) * X / L ≤ (P.card : ℝ) →
        ∀ (B : ℕ) (M : ℕ → ℝ) (H : Finset ℕ) (g : ℝ → ℝ),
          (B = 1 ∨ B.Prime) → (B : ℝ) ≤ Real.exp (c₁ * √L) →
          (∀ q ∈ Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
            |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
              (P.card : ℝ) / (q.totient : ℝ)| ≤ M q) →
          (∑ q ∈ (Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
            C * X * Real.exp (-c₂ * √L) →
          H.card = r → (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) →
          Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
          (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
          let γ := ∫ u : ℝ, (g u) ^ 2
          let α := ∫ u : ℝ, g u
          (32 * Real.log r)⁻¹ ≤ γ →
          (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ →
          (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ →
          d₁ * Real.log r * γ ≤ α ^ 2 →
          ∃ (w : ℕ → ℤ → ℝ) (A : ℝ), X ^ (-(1 / 20 : ℝ)) ≤ A ∧
            (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ X ^ (1 / 4 : ℝ)) ∧
              |(∑ n ∈ T, w p n) - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A)) ∧
            (∀ q ∈ V,
              let M₂ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
              |(∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)) - M₂| ≤ (1 / U ^ 4) * M₂) := by
  intro c c₁ c₂ C d₁ hc _hc₁ n3 hC b8
  filter_upwards [ἅ c c₂ C d₁] with x hx
  intro X L U y r P V T a8 B M H g hB _hB_exp k5 b3 b0 k7
    hg_meas hg01 hg_anti hg_supp γ α hγ_ge hmom1 hmom2 hα2_ge
  let s : ℝ := L ^ (1 / 100 : ℝ)
  obtain ⟨c1, τ, b7, h6, f, m6, f7, m7, c4⟩ := hx
  have ρ : 0 < L := by linarith
  have b6 : 0 < s := by linarith
  have ζ : 0 < X := by
    by_contra hle; push Not at hle
    have : L = 0 := by dsimp only [L]; rw [le_antisymm hle (Á x), log_zero]
    linarith
  have G : X = exp L := (exp_log ζ).symm
  have ε : ∀ k : ℕ, L ^ ((k : ℝ) / 100 : ℝ) = s ^ k := λ k ↦ by
    dsimp only [s]; rw [← ķ, ← rpow_mul ρ.le]; congr 1; ring
  have b : L = s ^ 100 := by have := ε 100; norm_num at this; exact this
  have g2 : L ^ (1 / 5 : ℝ) = s ^ 20 := by have := ε 20; norm_num at this; exact this
  have e9 : L ^ (9 / 20 : ℝ) = s ^ 45 := by have := ε 45; norm_num at this; exact this
  have g3 : √L = s ^ 50 := by rw [sqrt_eq_rpow]; have := ε 50; norm_num at this; exact this
  let δ : ℕ := ⌊L ^ (9 / 20 : ℝ)⌋₊
  let c3 : Ξ ℕ := (ϑ δ).filter (λ p ↦ ¬ p ∣ B)
  let W : ℕ := ∏ p ∈ c3, p
  let K : ℕ := W * B
  let η : ℝ := (L / 10) / r
  let R : ℕ := ⌊exp ((r : ℝ) * η)⌋₊
  have a1 : (r : ℝ) = (⌊s ^ 20⌋₊ : ℝ) := by dsimp only [r]; rw [g2]
  have v : (r : ℝ) ≤ s ^ 20 := a1 ▸ ď (by positivity)
  have e5 : (1 / 2 : ℝ) * s ^ 20 ≤ r := by linarith [a1, Nat.lt_floor_add_one (s ^ 20), ŝ f (show 1 ≤ 20 by omega)]
  have k1 : 16 ≤ r := by exact_mod_cast (by linarith [ŝ f (show 1 ≤ 20 by omega)] : (16 : ℝ) ≤ r)
  have o : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have b2 : (δ : ℝ) = (⌊s ^ 45⌋₊ : ℝ) := by dsimp only [δ]; rw [e9]
  have h7 : (δ : ℝ) ≤ s ^ 45 := b2 ▸ ď (by positivity)
  have b1 : (1 / 2 : ℝ) * s ^ 45 ≤ δ := by linarith [b2, Nat.lt_floor_add_one (s ^ 45), ŝ f (show 1 ≤ 45 by omega)]
  have f0 : 6 ≤ δ := by exact_mod_cast (by linarith [ŝ f (show 1 ≤ 45 by omega)] : (6 : ℝ) ≤ δ)
  have N : (0 : ℝ) < δ := by exact_mod_cast (by omega : 0 < δ)
  have k0 : (r : ℝ) ^ 2 ≤ s ^ 40 := (ê o.le v 2).trans_eq (by ring)
  have h8 : 4 * r ^ 2 ≤ δ := by exact_mod_cast (by linarith [Ŗ f (by norm_num : (8 : ℝ) ≤ 10 ^ 6) (show 40 + 1 ≤ 45 by omega)] : (4 * r ^ 2 : ℝ) ≤ δ)
  have F : 0 < η := by dsimp only [η]; positivity
  have ν : (r : ℝ) * η = L / 10 := mul_div_cancel₀ (L / 10) o.ne'
  have e0 : (1 / 10 : ℝ) * s ^ 80 ≤ η := by
    dsimp only [η]; rw [õ o, b]
    linarith [Ü v (by positivity : (0 : ℝ) ≤ (1 / 10 : ℝ) * s ^ 80), show (1 / 10 : ℝ) * s ^ 80 * s ^ 20 = s ^ 100 / 10 by ring]
  have χ : δ ≤ R := le_floor (by
    rw [ν, b]
    linarith [Ŗ f (by norm_num : (10 : ℝ) ≤ 10 ^ 6) (show 45 + 1 ≤ 100 by omega), ó (s ^ 100 / 10)])
  have e8 : 1 ≤ R := (by omega : 1 ≤ δ).trans χ
  have φ : (R : ℝ) ≤ exp (L / 10) := by dsimp only [R]; rw [ν]; exact ď (exp_nonneg _)
  have Z : ((R ^ 2 : ℕ) : ℝ) ≤ exp (L / 5) := by
    push_cast; exact (ê (Á R) φ 2).trans_eq (by rw [← İ]; congr 1; ring)
  have a4 : ((R ^ 2 : ℕ) : ℝ) + 3 ≤ exp L := by
    have h1 := Ü (by linarith [ó (4 * L / 5)] : (4 : ℝ) ≤ exp (4 * L / 5)) (ā (L / 5)).le
    rw [← ı, show L / 5 + 4 * L / 5 = L by ring] at h1
    linarith [one_le_exp (by linarith : (0 : ℝ) ≤ L / 5)]
  have c0 : (R : ℝ) + 3 ≤ exp L := by linarith [show (R : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) by exact_mod_cast (by nlinarith [e8] : R ≤ R ^ 2)]
  have c2 : (δ : ℝ) + 3 ≤ exp L := by linarith [show (δ : ℝ) ≤ R by exact_mod_cast χ]
  have g1 : R < x / 2 := by
    have f2 := Û (by linarith [ó (9 * L / 10)] : (10 : ℝ) ≤ exp (9 * L / 10)) (ā (L / 10)).le
    rw [← ı, show 9 * L / 10 + L / 10 = L by ring] at f2
    have h2 : X ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by dsimp only [X]; exact_mod_cast (by omega : x ≤ 2 * (x / 2) + 1)
    exact_mod_cast (by rw [G] at h2; linarith [one_le_exp (by linarith : (0 : ℝ) ≤ L / 10)] : (R : ℝ) < ((x / 2 : ℕ) : ℝ))
  have ι : ∀ p ∈ c3, p.Prime := λ p hp ↦ (Õ (Ë hp).1).2
  have ξ : Squarefree W := (Ľ c3 id λ p hp ↦ (ι p hp).one_le).mpr
    ⟨λ p hp ↦ (ι p hp).squarefree, λ p hp q hq n2 ↦ (coprime_primes (ι p hp) (ι q hq)).mpr n2⟩
  have e7 : W.primeFactors = c3 := ň ι
  have k2 : 1 ≤ W := ϰ ξ.ne_zero
  have t : ∀ p ∈ W.primeFactors, p ≤ δ := λ p hp ↦ (Õ (Ë (e7 ▸ hp)).1).1
  have Q : W.Coprime B := û λ p hp ↦ by
    rcases hB with rfl | hBp
    · exact Nat.coprime_one_right p
    · exact (coprime_primes (ι p hp) hBp).mpr λ e ↦ (Ë hp).2 (e ▸ dvd_rfl)
  have l : ∀ p : ℕ, p.Prime → p ≤ δ → p ∣ K := λ p n0 n1 ↦ by
    by_cases hpB : p ∣ B
    · exact dvd_mul_of_dvd_right hpB W
    · exact dvd_mul_of_dvd_left (à id (Ì ⟨Ö ⟨n1, n0⟩, hpB⟩)) B
  have z : (W : ℝ) ≤ exp (2 * s ^ 45) := by
    have f8 : W ≤ ∏ p ∈ ϑ δ, p :=
      Â (prod_pos λ p hp ↦ (Õ hp).2.pos) (ú _ _ id (filter_subset _ _))
    have n4 : (W : ℝ) ≤ (4 : ℝ) ^ δ := (show (W : ℝ) ≤ ∏ p ∈ ϑ δ, (p : ℝ) by rw [← Ė]; exact_mod_cast f8).trans (ŷ δ)
    have e6 : log (4 : ℝ) ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [Ď]
    refine n4.trans ((by rw [← ķ, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ĩ] : (4 : ℝ) ^ δ = exp ((δ : ℝ) * log 4)).trans_le ?_)
    exact ð (by linarith [é h7 e6 (ò (by norm_num : (1 : ℝ) ≤ 4)) (by positivity)])
  have g0 : W * R ^ 2 ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := le_floor (by
    rw [G, ← exp_mul]; push_cast
    refine ((é z (by exact_mod_cast Z) (í _) (ā _).le).trans_eq (exp_add _ _).symm).trans (ð ?_)
    rw [b]; linarith [Ŗ f (by norm_num : (20 : ℝ) ≤ 10 ^ 6) (show 45 + 1 ≤ 100 by omega)])
  have κ : 2 * r ^ 2 * x ≤ ⌊y⌋₊ := le_floor (by
    have f9 : s ^ 99 ≤ s ^ 100 * log U / U := by
      rw [õ (by linarith)]
      have h1 := Ü h6 (by positivity : 0 ≤ s ^ 99)
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ s ^ 100) b7
      linarith [show s ^ 99 * s = s ^ 100 by ring]
    have e1 : c * s ^ 99 * X ≤ y := by
      dsimp only [y]; rw [b]
      linarith [Ü f9 (by positivity : 0 ≤ c * X),
        show c * X * (s ^ 100 * log U / U) = c * X * s ^ 100 * log U / U by ring, show c * X * s ^ 99 = c * s ^ 99 * X by ring]
    have p3 : 100 * s ^ 98 ≤ c * s ^ 99 := by
      linarith [Û ((ö hc).mp m6) (by positivity : 0 ≤ s ^ 98), show c * s * s ^ 98 = c * s ^ 99 by ring]
    push_cast
    exact (Û (by linarith [spow' f (show 40 ≤ 98 by omega), show (0 : ℝ) ≤ s ^ 98 by positivity] : (2 : ℝ) * (r : ℝ) ^ 2 ≤ c * s ^ 99) ζ.le).trans e1)
  have k9 : X ≤ y := by
    have h1 : ((2 * r ^ 2 * x : ℕ) : ℝ) ≤ y := (by exact_mod_cast κ : ((2 * r ^ 2 * x : ℕ) : ℝ) ≤ ⌊y⌋₊).trans (ď (by dsimp only [y]; positivity))
    push_cast at h1; linarith [Û (by nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast (by omega : 1 ≤ r)] : (1 : ℝ) ≤ 2 * (r : ℝ) ^ 2) ζ.le]
  let eH : Ψ r ≃ ↥H := (Fintype.equivFinOfCardEq (by rw [card_coe]; exact b0)).symm
  let h : Ψ r → ℕ := λ i ↦ (eH i).1
  have E : ∀ i : Ψ r, (h i).Prime ∧ r < h i ∧ h i ≤ 2 * r ^ 2 := λ i ↦ k7 (eH i).1 (eH i).2
  have k6 : log (δ : ℝ) ≤ U := ñ N (h7.trans (by rw [b]; exact spow' f (by omega)))
  have f4 : log (r : ℝ) ≤ U := ñ o (v.trans (by rw [b]; exact spow' f (by omega)))
  have ω : U / 10 ≤ log (r : ℝ) := by
    have f2 : L ^ (1 / 10 : ℝ) = s ^ 10 := by have := ε 10; norm_num at this; exact this
    have h2 := ñ (rpow_pos_of_pos ρ _) (show L ^ (1 / 10 : ℝ) ≤ r by rw [f2]; linarith [Ŗ f (by norm_num : (2 : ℝ) ≤ 10 ^ 6) (show 10 + 1 ≤ 20 by omega)])
    rw [log_rpow ρ] at h2; linarith
  have k4 : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 := Ŷ (by omega) τ k6 ξ t hB
  have f1 : (B : ℝ) ≠ 0 := by rcases hB with rfl | hBp; norm_num; exact_mod_cast hBp.ne_zero
  have h0 : (1 / 2 : ℝ) ≤ (B.totient : ℝ) / B := by
    rcases hB with rfl | hBp
    · norm_num
    · rw [totient_prime hBp, cast_sub hBp.one_lt.le, Ę]
      have g4 : (2 : ℝ) ≤ B := (by exact_mod_cast hBp.two_le)
      rw [õ (by linarith only [g4])]; linarith only [g4]
  have a9 : ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) = ((W.totient : ℝ) / W) * ((B.totient : ℝ) / B) := by
    rw [totient_mul Q]; push_cast; ring
  have J : s ^ 35 / 20 ≤ ((K.totient : ℝ) / K) * η := by
    have n5 : 1 / (2 * s ^ 45) ≤ (K.totient : ℝ) / K := by
      dsimp only [K]; rw [a9]
      exact (show 1 / (2 * s ^ 45) = 1 / s ^ 45 * (1 / 2) by ring).trans_le
        (é ((Þ þ N h7).trans (Ū k2 (by omega) t)) h0 (by norm_num) (by positivity))
    exact (show s ^ 35 / 20 = 1 / (2 * s ^ 45) * ((1 / 10 : ℝ) * s ^ 80) by field_simp; ring).trans_le (é n5 e0 (by positivity) (by positivity))
  have σ : 1 / (32 * s) ≤ γ := by rw [Į]; exact (inv_anti₀ (by linarith) (by linarith)).trans hγ_ge
  have h9 : 0 < γ := lt_of_lt_of_le (by positivity) σ
  have O : 1 / s ≤ α := by
    have c9 : 0 ≤ α := MeasureTheory.integral_nonneg λ u ↦ (hg01 u).1
    have m2 : 1 / (32 * U) ≤ γ := by rw [Į]; exact (inv_anti₀ (by linarith) (by linarith)).trans hγ_ge
    have h1 : d₁ / 320 ≤ α ^ 2 := by
      have := (é (Ü ω b8.le) m2 (by positivity) (by positivity)).trans hα2_ge
      rwa [show d₁ * (U / 10) * (1 / (32 * U)) = d₁ / 320 by field_simp [show U ≠ 0 by linarith]; ring] at this
    have h3 : (1 / s) ^ 2 ≤ d₁ / 320 := by
      rw [div_pow, one_pow, ô (by positivity) (by norm_num)]
      linarith [Û ((ö b8).mp c4) b6.le, show d₁ * s * s = d₁ * s ^ 2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) c9 (h3.trans h1)
  obtain ⟨a2, a3, S, Y, c8, b5⟩ :=
    ἐ k1 f0 l F τ h6 f v b1 k4 J
      hg_meas hg01 hg_anti hg_supp rfl rfl σ O hmom1 hmom2
  set c7 := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * η)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
  set S2 := ∑ n ∈ c7, (g (log n / η)) ^ 2 / n.totient
  set S1 := ∑ n ∈ c7, g (log n / η) / n.totient
  set m0 := ((K.totient : ℝ) / K) * η * γ
  set m1 := ((K.totient : ℝ) / K) * η * α
  have υ : 0 < S2 := by linarith only [S]
  have a7 := ἄ k1 f0 h8 e8 l F rfl hg01 hg_anti hg_supp υ Y c8 b5
  dsimp only at a7
  set D := Ŀ (Ψ r) K R
  let f6 : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i, g (log (d i) / η)
  let k8 : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
    ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), f6 w / (∏ i, w i).totient
  have b9 : 16 * U ^ 2 + 8 ≤ L / 2 := by
    rw [b]; linarith [ê (by linarith only [τ]) h6 2, Ŗ f (by norm_num : (50 : ℝ) ≤ 10 ^ 6) (show 2 + 1 ≤ 100 by omega), show (8 : ℝ) ≤ s ^ 2 by nlinarith only [f]]
  have θ := Ἃ f0 l F rfl ν rfl c1 c0 k4 b9 hg01
  dsimp only at θ
  obtain ⟨w, m4, m3⟩ := ἀ ξ (ą W B) (Ą B W) Q l
    (by omega) e8 g1 (lt_of_le_of_lt χ g1) t κ g0 h (λ i j e ↦ eH.injective (Subtype.ext e)) (λ i ↦ (E i).2.2)
    D (λ _ hd ↦ ļ hd) k8 (exp (2 * (4 * U + 10) + (r : ℝ) * U)) (ā _).le θ.1 M k5
  set g7 : ℕ := ∏ p ∈ W.primeFactors, (p - (univ.image (λ i ↦ (h i : Φ p))).card)
  let A : ℝ := ((g7 : ℝ) / W) * S2 ^ r
  have k3 : exp (-4 * s ^ 40) ≤ (g7 : ℝ) / W := by
    refine (ð ?_).trans (Ἓ k1 rfl c2 ξ t h E)
    have m8 : (r : ℝ) * (4 * U + 10) ≤ 5 * s ^ 21 := by
      linarith only [é v (by linarith only [h6, f] : 4 * U + 10 ≤ 5 * s) (by linarith only [τ]) (by positivity), show s ^ 20 * (5 * s) = 5 * s ^ 21 by ring]
    linarith only [k0, m8, Ŗ f (by norm_num : (10 : ℝ) ≤ 10 ^ 6) (show 21 + 1 ≤ 40 by omega)]
  have β : exp (-4 * s ^ 40) ≤ A :=
    (mul_one _).symm.trans_le (é k3 (one_le_pow₀ S (n := r)) þ ((ā _).le.trans k3))
  have b4 : X ^ (-(1 / 20 : ℝ)) ≤ A := by
    rw [G, ← exp_mul]; refine (ð ?_).trans β; rw [b]
    linarith only [Ŗ f (by norm_num : (80 : ℝ) ≤ 10 ^ 6) (show 40 + 1 ≤ 100 by omega)]
  have ψ : 200 * (r : ℝ) ^ 2 / δ + 20 / √(r : ℝ) ≤ 1 / (8 * U ^ 4) := by
    have h1 : 200 * (r : ℝ) ^ 2 / δ ≤ 400 / s ^ 5 := by
      rw [ô N (by positivity)]
      linarith only [b1, Û k0 (by positivity : 0 ≤ s ^ 5), show s ^ 40 * s ^ 5 = s ^ 45 by ring]
    have h2 : 20 / √(r : ℝ) ≤ 40 / s ^ 10 := by
      have m5 : (1 / 2 : ℝ) * s ^ 10 ≤ √(r : ℝ) :=
        (le_sqrt (by positivity) o.le).mpr (by linarith only [e5, show ((1 / 2 : ℝ) * s ^ 10) ^ 2 = (1 / 4 : ℝ) * s ^ 20 by ring])
      rw [ô (sqrt_pos.mpr o) (by positivity)]; linarith only [m5]
    have n6 := Þ (by norm_num : (0 : ℝ) ≤ 40) (by positivity) (spow' f (show 5 ≤ 10 by omega))
    have g5 : 440 / s ^ 5 ≤ 1 / (8 * U ^ 4) := by
      rw [ô (by positivity) (by positivity)]
      linarith only [ê (by linarith only [τ]) h6 4, Ŗ f (by norm_num : (3520 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 5 by omega)]
    linarith only [h1, h2, n6, g5, show 400 / s ^ 5 + 40 / s ^ 5 = 440 / s ^ 5 by ring]
  refine ⟨w, A, b4, λ p hp ↦ ?_, λ q hq ↦ ?_⟩
  · obtain ⟨e3, a0, e2, e4⟩ := m4 p hp
    have a6 : |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → (d i).Coprime (e j)) then
          k8 d * k8 e / ((∏ i, (d i).lcm (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤ (1 / (8 * U ^ 4)) * S2 ^ r :=
      a7.1.trans (Û (by linarith only [ψ, (show 0 ≤ 180 * (r : ℝ) ^ 2 / δ by positivity),
        (show 0 ≤ 20 / √(r : ℝ) by positivity), (show 200 * (r : ℝ) ^ 2 / δ = 20 * (r : ℝ) ^ 2 / δ + 180 * (r : ℝ) ^ 2 / δ by ring)]) (î υ.le r))
    have c5 := ἑ ρ ζ G b τ h6 f v φ z k9 rfl β (å λ _ _ ↦ ï _) θ.2 a6 e4
    exact ⟨e3, a0, λ n ↦ (e2 n).trans c5.1, c5.2⟩
  · rw [show (∑ p ∈ P, ∑ m ∈ H, w p ((q : ℤ) - (m : ℤ) * p)) = ∑ p ∈ P, ∑ i : Ψ r, w p ((q : ℤ) - (h i : ℤ) * p) from
      á rfl λ p _ ↦ by rw [← sum_coe_sort H]; exact (Equiv.sum_comp eH (λ m : ↥H ↦ w p ((q : ℤ) - (m.1 : ℤ) * p))).symm]
    have a5 : |(∑ i₀ : Ψ r, ∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
          if (∀ i j : Ψ r, i ≠ j → (d i).Coprime (e j)) then k8 d * k8 e / ((∏ i, (d i).lcm (e i)).totient : ℝ) else 0) -
        (r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)| ≤ (1 / (8 * U ^ 4)) * ((r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)) := by
      set T0 := S2 ^ (r - 1) * S1 ^ 2
      rw [show (r : ℝ) * T0 = ∑ _i₀ : Ψ r, T0 by rw [sum_const, Ě, Ç, nsmul_eq_mul], ← ĕ]
      exact (ì _ _).trans ((ç λ i₀ _ ↦ (a7.2 i₀).trans (Û ψ (by positivity))).trans_eq (mul_sum _ _ _).symm)
    exact Ἀ k1 k2 f1 a9 h0 n3 hC b8 ζ b
      τ h6 f f7 m7 c4 v z a8 ν h9
      ((Û (Ü ω b8.le) h9.le).trans hα2_ge) rfl rfl
      (lt_of_lt_of_le (by positivity) (é J O (by positivity) (by positivity)))
      (lt_of_lt_of_le (by positivity) (é J σ (by positivity) (by positivity)))
      Y υ a3 a2 rfl β a5
      ((Ú sdiff_subset λ _ _ _ ↦ by positivity).trans (ō rfl a4))
      (å λ m hm ↦ (ï _).trans (k5 m (Ë hm).1 (Ë hm).2 1))
      (g3 ▸ b3) (m3 q hq)
end OMA_FGKMT_H4

end
end FgkmtInput1214
