import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Upper bound for distinct multiples in consecutive integer intervals (Erdos Problem 709).

Original clean-room formalization written from scratch using elementary combinatorics:
1. A fiberwise Cauchy-Schwarz bound for finite maps.
2. A four-projection inequality: if a - b is injective on G and the images of
   a, b, a + b, and a + 2 * b each have size at most R, then |G|^4 <= R^7.
3. On any block (s, s + 7 * M] covering multiples of S subset [1, M], setting
   p(d) = (s / d + 1) * d, a(d) = p(d), and b(d) = p(d) + 6 * d embeds the four
   projections via p(d), p(d) + 6 * d, p(d) + 3 * d, and p(d) + 4 * d into the block,
   yielding |S|^4 <= |B|^7.
4. Partitioning an interval of length >= 7 * k * M with k = ceil(n^(3/7)) into k
   disjoint blocks verifies Hall's marriage condition for every S subset A of size <= n,
   giving f(n) <= 7 * ceil(n^(3/7)) <= 14 * n^(3/7) = 14 * n^(1/2 - 1/14) for all n >= 1.
-/

namespace ErdosP709Proof

private lemma nat_le_of_pow_seven_le {a b : ℕ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := by
  by_contra hlt
  have h1 : (b + 1) ^ 7 ≤ a ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have h2 : (b + 1) ^ 7 =
      b ^ 7 + (7 * b ^ 6 + 21 * b ^ 5 + 35 * b ^ 4 +
        35 * b ^ 3 + 21 * b ^ 2 + 7 * b + 1) := by ring
  omega

private lemma fiber_cauchy_schwarz {α β : Type*} [DecidableEq β]
    (s : Finset α) (φ : α → β) :
    s.card ^ 2 ≤
      (s.image φ).card * ((s ×ˢ s).filter (fun p => φ p.1 = φ p.2)).card := by
  have hsum : s.card = ∑ y ∈ s.image φ, (s.filter (fun x => φ x = y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem φ hx)
  have hcs :
      (∑ y ∈ s.image φ, (s.filter (fun x => φ x = y)).card) ^ 2 ≤
        (s.image φ).card * ∑ y ∈ s.image φ, (s.filter (fun x => φ x = y)).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
      (s := s.image φ) (f := fun y => (s.filter (fun x => φ x = y)).card)
  have hmaps :
      (((s ×ˢ s).filter (fun p => φ p.1 = φ p.2) : Finset (α × α)) : Set (α × α)).MapsTo
        (fun p => φ p.1) (s.image φ) := by
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_image_of_mem φ (Finset.mem_product.mp hp'.1).1
  have hpairs :
      ((s ×ˢ s).filter (fun p => φ p.1 = φ p.2)).card =
        ∑ y ∈ s.image φ, (s.filter (fun x => φ x = y)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfib :
        ((s ×ˢ s).filter (fun p => φ p.1 = φ p.2)).filter (fun p => φ p.1 = y) =
          s.filter (fun x => φ x = y) ×ˢ s.filter (fun x => φ x = y) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        exact ⟨⟨h.1.1.1, h.2⟩, ⟨h.1.1.2, h.1.2.symm.trans h.2⟩⟩
      · intro h
        exact ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩
    rw [hfib, Finset.card_product, sq]
  rw [hsum, hpairs]
  exact hcs

private lemma four_proj_bound (G : Finset ℕ) (a b : ℕ → ℤ) (R : ℕ)
    (hinj : Set.InjOn (fun g => a g - b g) (G : Set ℕ))
    (ha : (G.image a).card ≤ R)
    (hb : (G.image b).card ≤ R)
    (hab : (G.image (fun g => a g + b g)).card ≤ R)
    (ha2b : (G.image (fun g => a g + 2 * b g)).card ≤ R) :
    G.card ^ 4 ≤ R ^ 7 := by
  let V : Finset (ℕ × ℕ) := (G ×ˢ G).filter (fun p => a p.1 = a p.2)
  have hGV : G.card ^ 2 ≤ R * V.card :=
    (fiber_cauchy_schwarz G a).trans (Nat.mul_le_mul_right V.card ha)
  let φ : ℕ × ℕ → ℤ × ℤ := fun p => (a p.1 + 2 * b p.1, b p.2)
  let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (V ×ˢ V).filter (fun t => φ t.1 = φ t.2)
  have hVimg : (V.image φ).card ≤ R ^ 2 := by
    have hsub : V.image φ ⊆ G.image (fun g => a g + 2 * b g) ×ˢ G.image b := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hpP.1, Finset.mem_image_of_mem _ hpP.2⟩
    calc (V.image φ).card
        ≤ (G.image (fun g => a g + 2 * b g) ×ˢ G.image b).card := Finset.card_le_card hsub
      _ = (G.image (fun g => a g + 2 * b g)).card * (G.image b).card := Finset.card_product _ _
      _ ≤ R * R := Nat.mul_le_mul ha2b hb
      _ = R ^ 2 := (sq R).symm
  have hVT : V.card ^ 2 ≤ R ^ 2 * T.card :=
    (fiber_cauchy_schwarz V φ).trans (Nat.mul_le_mul_right T.card hVimg)
  let ψ : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ × ℤ :=
    fun t => (a t.1.1 + b t.1.1, a t.1.2 + b t.1.2, b t.2.1)
  have hψ_inj : Set.InjOn ψ (T : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro t ht t' ht' heq
    have htF := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    have htP := Finset.mem_product.mp htF.1
    have ht1 := Finset.mem_filter.mp htP.1
    have ht2 := Finset.mem_filter.mp htP.2
    have ht1P := Finset.mem_product.mp ht1.1
    have ht2P := Finset.mem_product.mp ht2.1
    have hφt1 : a t.1.1 + 2 * b t.1.1 = a t.2.1 + 2 * b t.2.1 := congrArg Prod.fst htF.2
    have hφt2 : b t.1.2 = b t.2.2 := congrArg Prod.snd htF.2
    have htF' := Finset.mem_filter.mp (Finset.mem_coe.mp ht')
    have htP' := Finset.mem_product.mp htF'.1
    have ht1' := Finset.mem_filter.mp htP'.1
    have ht2' := Finset.mem_filter.mp htP'.2
    have ht1P' := Finset.mem_product.mp ht1'.1
    have ht2P' := Finset.mem_product.mp ht2'.1
    have hφt1' : a t'.1.1 + 2 * b t'.1.1 = a t'.2.1 + 2 * b t'.2.1 := congrArg Prod.fst htF'.2
    have hφt2' : b t'.1.2 = b t'.2.2 := congrArg Prod.snd htF'.2
    have hu : a t.1.1 + b t.1.1 = a t'.1.1 + b t'.1.1 := congrArg Prod.fst heq
    have hv : a t.1.2 + b t.1.2 = a t'.1.2 + b t'.1.2 := congrArg (fun z => z.2.1) heq
    have hw : b t.2.1 = b t'.2.1 := congrArg (fun z => z.2.2) heq
    have ha1 : a t.1.1 = a t.1.2 := ht1.2
    have ha2 : a t.2.1 = a t.2.2 := ht2.2
    have ha1' : a t'.1.1 = a t'.1.2 := ht1'.2
    have ha2' : a t'.2.1 = a t'.2.2 := ht2'.2
    have hy1 : t.2.2 = t'.2.2 := by
      apply hinj (Finset.mem_coe.mpr ht2P.2) (Finset.mem_coe.mpr ht2P'.2)
      linarith
    have hay1 : a t.2.2 = a t'.2.2 := congrArg a hy1
    have hby1 : b t.2.2 = b t'.2.2 := congrArg b hy1
    have hy0 : t.1.2 = t'.1.2 := by
      apply hinj (Finset.mem_coe.mpr ht1P.2) (Finset.mem_coe.mpr ht1P'.2)
      linarith
    have hay0 : a t.1.2 = a t'.1.2 := congrArg a hy0
    have hx0 : t.1.1 = t'.1.1 := by
      apply hinj (Finset.mem_coe.mpr ht1P.1) (Finset.mem_coe.mpr ht1P'.1)
      linarith
    have hx1 : t.2.1 = t'.2.1 := by
      apply hinj (Finset.mem_coe.mpr ht2P.1) (Finset.mem_coe.mpr ht2P'.1)
      linarith
    exact Prod.ext (Prod.ext hx0 hy0) (Prod.ext hx1 hy1)
  have hT : T.card ≤ R ^ 3 := by
    have hsub :
        T.image ψ ⊆
          G.image (fun g => a g + b g) ×ˢ
            (G.image (fun g => a g + b g) ×ˢ G.image b) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      have htP := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
      have ht1P := Finset.mem_product.mp (Finset.mem_filter.mp htP.1).1
      have ht2P := Finset.mem_product.mp (Finset.mem_filter.mp htP.2).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ ht1P.1,
          Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ ht1P.2, Finset.mem_image_of_mem _ ht2P.1⟩⟩
    calc T.card
        = (T.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
      _ ≤ (G.image (fun g => a g + b g) ×ˢ
            (G.image (fun g => a g + b g) ×ˢ G.image b)).card := Finset.card_le_card hsub
      _ = (G.image (fun g => a g + b g)).card *
            ((G.image (fun g => a g + b g)).card * (G.image b).card) := by
          rw [Finset.card_product, Finset.card_product]
      _ ≤ R * (R * R) := Nat.mul_le_mul hab (Nat.mul_le_mul hab hb)
      _ = R ^ 3 := by ring
  calc G.card ^ 4
      = (G.card ^ 2) ^ 2 := by ring
    _ ≤ (R * V.card) ^ 2 := Nat.pow_le_pow_left hGV 2
    _ = R ^ 2 * V.card ^ 2 := by ring
    _ ≤ R ^ 2 * (R ^ 2 * T.card) := Nat.mul_le_mul_left (R ^ 2) hVT
    _ ≤ R ^ 2 * (R ^ 2 * R ^ 3) :=
        Nat.mul_le_mul_left (R ^ 2) (Nat.mul_le_mul_left (R ^ 2) hT)
    _ = R ^ 7 := by ring

private lemma one_block_bound (S : Finset ℕ) (M s : ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ M) :
    S.card ^ 4 ≤
      ((Finset.Ioc s (s + 7 * M)).filter (fun x => ∃ d ∈ S, d ∣ x)).card ^ 7 := by
  let B : Finset ℕ := (Finset.Ioc s (s + 7 * M)).filter (fun x => ∃ d ∈ S, d ∣ x)
  let p : ℕ → ℕ := fun d => (s / d + 1) * d
  have hp_mem : ∀ d ∈ S, ∀ m : ℕ, m ≤ 6 → p d + m * d ∈ B := by
    intro d hd m hm
    have ⟨hd1, hdM⟩ := hS d hd
    have hdm := Nat.div_add_mod s d
    have hmod := Nat.mod_lt s (by omega : 0 < d)
    have hmul : p d = d * (s / d) + d := by dsimp only [p]; ring
    have hlo : s < p d := by omega
    have hhi : p d ≤ s + d := by omega
    have hmd : m * d ≤ 6 * d := Nat.mul_le_mul_right d hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact ⟨d, hd, ⟨s / d + 1 + m, by dsimp only [p]; ring⟩⟩
  let a : ℕ → ℤ := fun d => (p d : ℤ)
  let b : ℕ → ℤ := fun d => ((p d + 6 * d : ℕ) : ℤ)
  have hinj : Set.InjOn (fun d => a d - b d) (S : Set ℕ) := by
    intro d₁ _ d₂ _ h
    simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    exact Nat.cast_inj.mp (by linarith : (d₁ : ℤ) = (d₂ : ℤ))
  have ha : (S.image a).card ≤ B.card := by
    have hsub : S.image a ⊆ B.image (fun x : ℕ => (x : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
      refine Finset.mem_image.mpr ⟨p d, ?_, rfl⟩
      simpa using hp_mem d hd 0 (by omega)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hb : (S.image b).card ≤ B.card := by
    have hsub : S.image b ⊆ B.image (fun x : ℕ => (x : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
      exact Finset.mem_image.mpr ⟨p d + 6 * d, hp_mem d hd 6 (by omega), rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hab : (S.image (fun d => a d + b d)).card ≤ B.card := by
    have hsub : S.image (fun d => a d + b d) ⊆ B.image (fun x : ℕ => 2 * (x : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
      refine Finset.mem_image.mpr ⟨p d + 3 * d, hp_mem d hd 3 (by omega), ?_⟩
      simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have ha2b : (S.image (fun d => a d + 2 * b d)).card ≤ B.card := by
    have hsub : S.image (fun d => a d + 2 * b d) ⊆ B.image (fun x : ℕ => 3 * (x : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
      refine Finset.mem_image.mpr ⟨p d + 4 * d, hp_mem d hd 4 (by omega), ?_⟩
      simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact four_proj_bound S a b B.card hinj ha hb hab ha2b

private lemma exists_distinct_multiples_of_pow (n k : ℕ) (hk_pos : 1 ≤ k) (hk_pow : n ^ 3 ≤ k ^ 7)
    (A : Finset ℕ) (hA_card : A.card = n) (hA_ge : ∀ a ∈ A, 2 ≤ a)
    (start len : ℕ) (hlen_real : ((7 * k : ℕ) : ℝ) * ((A.sup id : ℕ) : ℝ) ≤ (len : ℝ)) :
    ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
      ∀ a ∈ A, start < choice a ∧ choice a ≤ start + len ∧ a ∣ choice a := by
  let M : ℕ := A.sup id
  have hlen_cast : ((7 * k * M : ℕ) : ℝ) ≤ (len : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hlen_real ⊢
    exact hlen_real
  have hlen : 7 * k * M ≤ len := Nat.cast_le.mp hlen_cast
  let t : {a : ℕ // a ∈ A} → Finset ℕ :=
    fun a => (Finset.Ioc start (start + len)).filter (fun x => a.1 ∣ x)
  have hall : ∀ u : Finset {a : ℕ // a ∈ A}, u.card ≤ (u.biUnion t).card := by
    intro u
    let S : Finset ℕ := u.image Subtype.val
    have hSu : S.card = u.card := Finset.card_image_of_injective u Subtype.val_injective
    have hSA : S ⊆ A := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨x, _, rfl⟩
      exact x.2
    have hSn : S.card ≤ n := hA_card ▸ Finset.card_le_card hSA
    have hS_bnd : ∀ d ∈ S, 1 ≤ d ∧ d ≤ M := by
      intro d hd
      have hdA : d ∈ A := hSA hd
      have hd2 : 2 ≤ d := hA_ge d hdA
      exact ⟨by omega, Finset.le_sup (f := id) hdA⟩
    let B : ℕ → Finset ℕ := fun j =>
      (Finset.Ioc (start + 7 * j * M) (start + 7 * (j + 1) * M)).filter
        (fun x => ∃ d ∈ S, d ∣ x)
    have hstep : ∀ j : ℕ, S.card ≤ k * (B j).card := by
      intro j
      have h1blk : S.card ^ 4 ≤ (B j).card ^ 7 := by
        have heq : start + 7 * (j + 1) * M = start + 7 * j * M + 7 * M := by ring
        dsimp only [B]
        rw [heq]
        exact one_block_bound S M (start + 7 * j * M) hS_bnd
      have hpow7 : S.card ^ 7 ≤ (k * (B j).card) ^ 7 := by
        calc S.card ^ 7
            = S.card ^ 3 * S.card ^ 4 := by ring
          _ ≤ n ^ 3 * S.card ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hSn 3)
          _ ≤ k ^ 7 * (B j).card ^ 7 := Nat.mul_le_mul hk_pow h1blk
          _ = (k * (B j).card) ^ 7 := by ring
      exact nat_le_of_pow_seven_le hpow7
    have hsum : k * S.card ≤ k * ∑ j ∈ Finset.range k, (B j).card := by
      calc k * S.card
          = ∑ _j ∈ Finset.range k, S.card := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range k, k * (B j).card :=
              Finset.sum_le_sum fun j _ => hstep j
        _ = k * ∑ j ∈ Finset.range k, (B j).card := by
              rw [Finset.mul_sum]
    have hS_le_sum : S.card ≤ ∑ j ∈ Finset.range k, (B j).card :=
      Nat.le_of_mul_le_mul_left hsum (by omega : 0 < k)
    have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint B := by
      intro i _ j _ hij
      change Disjoint (B i) (B j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hxi).1
      have hj := Finset.mem_Ioc.mp (Finset.mem_filter.mp hxj).1
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : 7 * (i + 1) * M ≤ 7 * j * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left 7 hlt)
        omega
      · have : 7 * (j + 1) * M ≤ 7 * i * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left 7 hgt)
        omega
    have hsub : (Finset.range k).biUnion B ⊆ u.biUnion t := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      have hjlt : j + 1 ≤ k := Finset.mem_range.mp hj
      have hfilt := Finset.mem_filter.mp hxj
      have hioc := Finset.mem_Ioc.mp hfilt.1
      rcases hfilt.2 with ⟨d, hdS, hdx⟩
      rcases Finset.mem_image.mp hdS with ⟨a, hau, rfl⟩
      have hjm : 7 * (j + 1) * M ≤ 7 * k * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_left 7 hjlt)
      exact Finset.mem_biUnion.mpr
        ⟨a, hau, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hdx⟩⟩
    calc u.card
        = S.card := hSu.symm
      _ ≤ ∑ j ∈ Finset.range k, (B j).card := hS_le_sum
      _ = ((Finset.range k).biUnion B).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (u.biUnion t).card := Finset.card_le_card hsub
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall with ⟨g, hginj, hgmem⟩
  let choice : ℕ → ℕ := fun a => if h : a ∈ A then g ⟨a, h⟩ else 0
  refine ⟨choice, ?_, ?_⟩
  · intro x hx y hy hxy
    have hgx : choice x = g ⟨x, hx⟩ := dite_eq_left hx
    have hgy : choice y = g ⟨y, hy⟩ := dite_eq_left hy
    have heq : (⟨x, hx⟩ : {a : ℕ // a ∈ A}) = ⟨y, hy⟩ :=
      hginj (hgx.symm.trans (hxy.trans hgy))
    exact congrArg Subtype.val heq
  · intro a ha
    have hga : choice a = g ⟨a, ha⟩ := dite_eq_left ha
    rw [hga]
    have hm := Finset.mem_filter.mp (hgmem ⟨a, ha⟩)
    have hioc := Finset.mem_Ioc.mp hm.1
    exact ⟨hioc.1, hioc.2, hm.2⟩

private lemma bddBelow_admissible (n : ℕ) (hn : 1 ≤ n) :
    BddBelow {c : ℝ |
      ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
        ∀ start len : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (len : ℝ) →
          ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
            ∀ a ∈ A, start < choice a ∧ choice a ≤ start + len ∧ a ∣ choice a} := by
  refine ⟨0, ?_⟩
  intro c hc
  by_contra hlt
  have hneg : c < 0 := lt_of_not_ge hlt
  let A0 : Finset ℕ := Finset.Icc 2 (n + 1)
  have hA0_card : A0.card = n := by
    dsimp only [A0]
    rw [Nat.card_Icc]
    omega
  have hA0_ge : ∀ a ∈ A0, 2 ≤ a := fun a ha => (Finset.mem_Icc.mp ha).1
  have hmul : c * ((A0.sup id : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
  rcases hc A0 hA0_card hA0_ge 0 0 hmul with ⟨choice, _, hch⟩
  have h2 : 2 ∈ A0 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hbd := hch 2 h2
  omega

private lemma ceil_three_sevenths_props (n : ℕ) (hn : 1 ≤ n) :
    let k : ℕ := ⌈(n : ℝ) ^ ((3 : ℝ) / 7)⌉₊
    1 ≤ k ∧ n ^ 3 ≤ k ^ 7 ∧ ((7 * k : ℕ) : ℝ) ≤ 14 * (n : ℝ) ^ ((3 : ℝ) / 7) := by
  intro k
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_le.mpr hn
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 7) :=
    Real.one_le_rpow hn_ge1 (by norm_num)
  have hr_le_k : (n : ℝ) ^ ((3 : ℝ) / 7) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_real : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    rw [Nat.cast_one]
    exact hr_ge1.trans hr_le_k
  have hk_ge1 : 1 ≤ k := Nat.cast_le.mp hk_real
  have hpow : n ^ 3 ≤ k ^ 7 := by
    have h1 : ((n : ℝ) ^ ((3 : ℝ) / 7)) ^ (7 : ℝ) ≤ (k : ℝ) ^ (7 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hn_nonneg _) hr_le_k (by norm_num)
    rw [← Real.rpow_mul hn_nonneg] at h1
    have hexp : ((3 : ℝ) / 7) * (7 : ℝ) = (3 : ℝ) := by norm_num
    rw [hexp] at h1
    have h3 : (n : ℝ) ^ (3 : ℝ) = ((n ^ 3 : ℕ) : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    have h7 : (k : ℝ) ^ (7 : ℝ) = ((k ^ 7 : ℕ) : ℝ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    rw [h3, h7] at h1
    exact Nat.cast_le.mp h1
  have hk_lt : (k : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 7) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hn_nonneg _)
  have h7k : ((7 * k : ℕ) : ℝ) ≤ 14 * (n : ℝ) ^ ((3 : ℝ) / 7) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact ⟨hk_ge1, hpow, h7k⟩

private theorem erdos_709 :
(
letI := Classical.propDecidable;
let HasDistinctMultiples (A : Finset ℕ) (start len : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, start < choice a ∧ choice a ≤ start + len ∧ a ∣ choice a;
let IsAdmissible (n : ℕ) (c : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ start len : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (len : ℝ) →
      HasDistinctMultiples A start len;
let f (n : ℕ) : ℝ := sInf {c : ℝ | IsAdmissible n c};
∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n : ℕ in Filter.atTop, f n ≤ C * (n : ℝ) ^ (1 / 2 - c)
) := by
  refine ⟨(1 : ℝ) / 14, by norm_num, (14 : ℝ), by norm_num, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hexp : (1 : ℝ) / 2 - (1 : ℝ) / 14 = (3 : ℝ) / 7 := by norm_num
  rw [hexp]
  have ⟨hk_ge1, hpow, h7k⟩ := ceil_three_sevenths_props n hn
  let k : ℕ := ⌈(n : ℝ) ^ ((3 : ℝ) / 7)⌉₊
  have hadm :
      ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
        ∀ start len : ℕ, ((7 * k : ℕ) : ℝ) * ((A.sup id : ℕ) : ℝ) ≤ (len : ℝ) →
          ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
            ∀ a ∈ A, start < choice a ∧ choice a ≤ start + len ∧ a ∣ choice a :=
    fun A hAc hAg s l hl => exists_distinct_multiples_of_pow n k hk_ge1 hpow A hAc hAg s l hl
  have hinf :
      sInf {c : ℝ |
        ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
          ∀ start len : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (len : ℝ) →
            ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
              ∀ a ∈ A, start < choice a ∧ choice a ≤ start + len ∧ a ∣ choice a} ≤
        ((7 * k : ℕ) : ℝ) :=
    csInf_le (bddBelow_admissible n hn) hadm
  exact hinf.trans h7k

end ErdosP709Proof

theorem Conjectures.Erdos.P709 :
(
letI := Classical.propDecidable;
let HasDistinctMultiples (A : Finset ℕ) (start len : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, start < choice a ∧ choice a ≤ start + len ∧ a ∣ choice a;
let IsAdmissible (n : ℕ) (c : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ start len : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (len : ℝ) →
      HasDistinctMultiples A start len;
let f (n : ℕ) : ℝ := sInf {c : ℝ | IsAdmissible n c};
∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n : ℕ in Filter.atTop, f n ≤ C * (n : ℝ) ^ (1 / 2 - c)
) :=
  ErdosP709Proof.erdos_709
