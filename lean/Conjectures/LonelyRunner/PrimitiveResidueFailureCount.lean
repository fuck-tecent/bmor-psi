import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Interval.Finset.Nat

namespace PrimitiveResidues

def B (p d : ℕ) : ℤ :=
  (d : ℤ)^19 - ((d : ℤ)-1)^19 - ((d / p : ℕ) : ℤ)^19 + (((d / p : ℕ) : ℤ)-1)^19

def F (p n z : ℕ) : ℤ :=
  let s := (p - 1) / 2
  ∑ j ∈ Finset.range (s + 1),
    (-1 : ℤ)^j * (Nat.choose s j : ℤ) * (((p - 1 - 2 * j + z : ℕ) : ℤ)^n)

def Fails (d : ℕ) (x : Fin 19 → ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a < d → Nat.Coprime a d →
    ∃ i, let r := a * x i % d
         20 * min r (d - r) < d

def red (p : ℕ) (hp : 0 < p) (x : Fin 19 → ℕ) : Fin 19 → Fin p :=
  fun i => ⟨x i % p, Nat.mod_lt _ hp⟩

def Cover (p : ℕ) (J : Finset (Fin 19)) (w : Fin 19 → Fin p) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ (p-1)/2 →
    ∃ i ∈ J, (w i).val = t ∨ (w i).val = p-t

def Basic (p d : ℕ) (w : Fin 19 → Fin d) : Prop :=
  (∃ i, (w i).val = 0) ∧ (∃ i, ¬ p ∣ (w i).val)

def EvenBlock (E : Finset (Fin 19)) (w : Fin 19 → Fin 16) : Prop :=
  (∃ i, (w i).val = 0) ∧ (∀ i, i ∈ E ↔ 2 ∣ (w i).val)

def BigBlock (p : ℕ) (w : Fin 19 → Fin p) : Prop :=
  ((∃ i, (w i).val = 0) ∨ Cover p Finset.univ w) ∧ (∃ i, (w i).val ≠ 0)

def PairBlock (p : ℕ) (E : Finset (Fin 19)) (w : Fin 19 → Fin p) : Prop :=
  Basic p p w ∧ ((∃ i ∈ E, (w i).val = 0) ∨ Cover p Eᶜ w)

end PrimitiveResidues

namespace PrimitiveResidues
open scoped Classical

theorem crt_count (D : Finset ℕ) (M : ℕ)
    (hm : M = ∏ d ∈ D, d) (hn : ∀ d ∈ D, 0 < d)
    (hco : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Nat.Coprime a b)
    (P : (d : ℕ) → (Fin 19 → Fin d) → Prop)
    (A : (Fin 19 → Fin M) → Prop)
    (he : ∀ v, A v ↔ ∀ d, ∀ hd : d ∈ D, P d (red d (hn d hd) (fun i => (v i).val))) :
    ((Finset.univ.filter A).card : ℤ) =
      ∏ d ∈ D, ((Finset.univ.filter (P d)).card : ℤ) := by
  let r : (Fin 19 → Fin M) → (∀ d : D, Fin 19 → Fin d.val) :=
    fun v d => red d.val (hn _ d.property) (fun i => (v i).val)
  have hs : (∏ d : D, d.val) = M := by
    rw [hm]
    exact Finset.prod_finset_coe id D
  have hr : Function.Bijective r := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro w
      let s : D → ℕ := fun d => d.val
      have nz : ∀ d ∈ (Finset.univ : Finset D), s d ≠ 0 := fun d _ => (hn _ d.2).ne'
      have co : Set.Pairwise (↑(Finset.univ : Finset D) : Set D)
          (fun a b => Nat.Coprime (s a) (s b)) := by
        intro a _ b _ hab
        exact hco _ a.property _ b.property (fun h => hab (Subtype.ext h))
      let a (i : Fin 19) (d : D) := (w d i).val
      let z (i : Fin 19) := Nat.chineseRemainderOfFinset (a i) s Finset.univ nz co
      have hz (i) : (z i).val < M := by
        rw [← hs]
        exact Nat.chineseRemainderOfFinset_lt_prod (a i) s nz co
      refine ⟨fun i => ⟨(z i).val, hz i⟩, ?_⟩
      funext d i
      apply Fin.ext
      exact Eq.trans ((z i).property d (Finset.mem_univ d) : (z i).val % d.val =
        (w d i).val % d.val) (Nat.mod_eq_of_lt (w d i).isLt)
    · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Finset.prod_pow,
        hs]
  let Y := Fintype.piFinset (fun d : D => Finset.univ.filter (P d.val))
  have hy (v) : r v ∈ Y ↔ A v := by
    rw [he]
    simp only [Y, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.val d.property⟩
  have hc : (Finset.univ.filter A).card = Y.card := by
    refine Finset.card_bij (fun v _ => r v) ?_ ?_ ?_
    · exact fun v hv => (hy v).mpr (Finset.mem_filter.mp hv).2
    · exact fun _ _ _ _ h => hr.1 h
    · intro w hw
      obtain ⟨v, rfl⟩ := hr.2 w
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy v).mp hw⟩, rfl⟩
  rw [hc]
  dsimp only [Y]
  rw [Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_finset_coe (fun d => ((Finset.univ.filter (P d)).card : ℤ)) D

end PrimitiveResidues

namespace PrimitiveResidues

theorem low_test (d : ℕ) (x : Fin 19 → ℕ) (hl : 1 < d) (hu : d < 20) :
    Fails d x ↔ ∃ i, d ∣ x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h 1 (by decide) hl (Nat.coprime_one_left _)
    simp only [one_mul] at hi
    refine ⟨i, Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
    have := Nat.mod_lt (x i) (by omega : 0 < d)
    omega
  · rintro ⟨i, hi⟩ a _ _ _
    refine ⟨i, ?_⟩
    simp [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hi a), show 0 < d by omega]

private def Sgn (d u t : ℕ) : Prop :=
  u ≡ t [MOD d] ∨ u + t ≡ 0 [MOD d]

private theorem edge (d u : ℕ) (hl : 20 < d) (hu : d < 40) :
    20 * min (u % d) (d - u % d) < d ↔ d ∣ u ∨ Sgn d u 1 := by
  have hr := Nat.mod_lt u (by omega : 0 < d)
  have h1 : 1 < d := by omega
  unfold Sgn Nat.ModEq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h1, Nat.add_mod, Nat.mod_eq_of_lt h1,
    Nat.zero_mod]
  by_cases h : u % d + 1 < d
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show u % d + 1 = d by omega, Nat.mod_self]
    omega

private theorem invert {d a t : ℕ} (ha : Nat.Coprime a d) (hi : a * t ≡ 1 [MOD d])
    (u : ℕ) : Sgn d (a * u) 1 ↔ Sgn d u t := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Nat.ModEq.cancel_left_of_coprime ha.symm (h.trans hi.symm))
    · have hh : a * (u + t) ≡ a * 0 [MOD d] := by
        rw [Nat.mul_add, Nat.mul_zero]
        exact (hi.add_left _).trans h
      exact Or.inr (Nat.ModEq.cancel_left_of_coprime ha.symm hh)
  · rintro (h | h)
    · exact Or.inl ((h.mul_left a).trans hi)
    · have hh := h.mul_left a
      rw [Nat.mul_add, Nat.mul_zero] at hh
      exact Or.inr ((hi.symm.add_left _).trans hh)

private theorem wide (d : ℕ) (x : Fin 19 → ℕ) (hl : 20 < d) (hu : d < 40) :
    Fails d x ↔ (∃ i, d ∣ x i) ∨
      ∀ t : ℕ, t < d → Nat.Coprime t d → ∃ i, Sgn d (x i) t := by
  have h1 : 1 < d := by omega
  constructor
  · intro h
    by_cases hz : ∃ i, d ∣ x i
    · exact Or.inl hz
    right
    intro t _ ht
    obtain ⟨a, ha, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime ht h1
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at hi)
    have hinv : a * t ≡ 1 [MOD d] := by
      rw [Nat.ModEq, Nat.mul_comm, Nat.mod_eq_of_lt h1]
      exact hi
    have hc := Nat.coprime_of_mul_modEq_one t hinv
    obtain ⟨i, hbad⟩ := h a ha0 ha hc
    rcases (edge d _ hl hu).mp hbad with hzero | hs
    · exact (hz ⟨i, hc.symm.dvd_of_dvd_mul_left hzero⟩).elim
    exact ⟨i, (invert hc hinv _).mp hs⟩
  · rintro (⟨i, hi⟩ | h) a _ _ hc
    · exact ⟨i, (edge d _ hl hu).mpr (Or.inl (dvd_mul_of_dvd_right hi a))⟩
    obtain ⟨t, ht, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
    have hinv : a * t ≡ 1 [MOD d] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1]
      exact hi
    have ht' := Nat.coprime_of_mul_modEq_one a
      (show t * a ≡ 1 [MOD d] by rw [Nat.mul_comm]; exact hinv)
    obtain ⟨i, hs⟩ := h t ht ht'
    exact ⟨i, (edge d _ hl hu).mpr (Or.inr ((invert hc hinv _).mpr hs))⟩

private theorem sgn_iff {p t : ℕ} (ht : 0 < t) (hlt : t < p) (u : ℕ) :
    Sgn p u t ↔ u % p = t ∨ u % p = p - t := by
  have hz : p - t + t ≡ 0 [MOD p] := by
    rw [Nat.sub_add_cancel hlt.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hn : u + t ≡ 0 [MOD p] ↔ u ≡ p - t [MOD p] :=
    ⟨fun h => Nat.ModEq.add_right_cancel' t (h.trans hz.symm),
      fun h => (h.add_right t).trans hz⟩
  rw [Sgn, hn]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : p - t < p)]

private theorem cover_all (p : ℕ) (hp : p.Prime) (hl : 2 < p) (x : Fin 19 → ℕ)
    (J : Finset (Fin 19)) :
    Cover p J (red p hp.pos x) ↔
      ∀ t : ℕ, 0 < t → t < p → ∃ i ∈ J, Sgn p (x i) t := by
  constructor
  · intro h t ht htp
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hm : 1 ≤ min t (p - t) := by omega
    have hs : min t (p - t) ≤ (p - 1) / 2 := by omega
    obtain ⟨i, hij, hi⟩ := h _ hm hs
    refine ⟨i, hij, (sgn_iff ht htp _).mpr ?_⟩
    simp only [red] at hi
    omega
  · intro h t ht hs
    have htp : t < p := by omega
    obtain ⟨i, hij, hi⟩ := h t ht htp
    exact ⟨i, hij, (sgn_iff ht htp _).mp hi⟩

theorem big_test (p : ℕ) (x : Fin 19 → ℕ) (hp : p.Prime) (hl : 20 < p) (hu : p < 40) :
    Fails p x ↔ (∃ i, p ∣ x i) ∨ Cover p Finset.univ (red p hp.pos x) := by
  rw [wide p x hl hu, cover_all p hp (by omega)]
  apply or_congr_right
  constructor
  · intro h t ht htp
    have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht htp)).symm
    obtain ⟨i, hi⟩ := h t htp hc
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro h t htp hc
    have hn := hp.coprime_iff_not_dvd.mp hc.symm
    have ht : 0 < t := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
    obtain ⟨i, _, hi⟩ := h t ht htp
    exact ⟨i, hi⟩

private theorem sgn_pair {p t : ℕ} (hc : Nat.Coprime 2 p) (ht : ¬ 2 ∣ t) (u : ℕ) :
    Sgn (2 * p) u t ↔ ¬ 2 ∣ u ∧ Sgn p u t := by
  have hm : u ≡ t [MOD 2] ↔ ¬ 2 ∣ u := by unfold Nat.ModEq; omega
  have ha : u + t ≡ 0 [MOD 2] ↔ ¬ 2 ∣ u := by unfold Nat.ModEq; omega
  unfold Sgn
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, ← Nat.modEq_and_modEq_iff_modEq_mul hc,
    hm, ha, and_or_left]

private theorem sgn_mod (p u t : ℕ) : Sgn p u t ↔ Sgn p u (t % p) := by
  have h := Nat.mod_modEq t p
  exact or_congr ⟨fun e => e.trans h.symm, fun e => e.trans h⟩
    ⟨fun e => (h.add_left u).trans e, fun e => (h.symm.add_left u).trans e⟩

theorem pair_test (p : ℕ) (x : Fin 19 → ℕ) (E : Finset (Fin 19)) (hp : p.Prime)
    (hl : 10 < p) (hu : p < 20) (he : ∀ i, i ∈ E ↔ 2 ∣ x i) :
    Fails (2*p) x ↔ (∃ i ∈ E, p ∣ x i) ∨ Cover p Eᶜ (red p hp.pos x) := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hco : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  rw [wide (2*p) x (by omega) (by omega), cover_all p hp (by omega)]
  apply or_congr
  · apply exists_congr
    intro i
    rw [he i]
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hco.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  constructor
  · intro h t ht htp
    have hlift : ∃ a : ℕ, a < 2 * p ∧ ¬ 2 ∣ a ∧ a % p = t := by
      obtain ⟨k, hk⟩ := hodd
      by_cases heven : 2 ∣ t
      · exact ⟨t + p, by omega, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt htp]⟩
      exact ⟨t, by omega, heven, Nat.mod_eq_of_lt htp⟩
    obtain ⟨a, ha, ho, hr⟩ := hlift
    have hc : Nat.Coprime a (2 * p) := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm,
        (hp.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero, hr]; omega)).symm⟩
    obtain ⟨i, hi⟩ := h a ha hc
    obtain ⟨hn, hsg⟩ := (sgn_pair hco ho _).mp hi
    refine ⟨i, Finset.mem_compl.mpr (mt (he i).mp hn), ?_⟩
    rw [← hr]
    exact (sgn_mod p _ a).mp hsg
  · intro h t _ hc
    obtain ⟨h2, hpr⟩ := Nat.coprime_mul_iff_right.mp hc
    have ht := Nat.prime_two.coprime_iff_not_dvd.mp h2.symm
    have hn := hp.coprime_iff_not_dvd.mp hpr.symm
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    obtain ⟨i, hei, hi⟩ := h (t % p) (by omega) (Nat.mod_lt t hp.pos)
    exact ⟨i, (sgn_pair hco ht _).mpr ⟨mt (he i).mpr (Finset.mem_compl.mp hei),
      (sgn_mod p _ t).mpr hi⟩⟩

end PrimitiveResidues

namespace PrimitiveResidues

open Finset
open scoped Classical

private def letters (p : ℕ) (T : Finset ℕ) (z : ℕ) : Finset (Fin p) :=
  univ.filter fun x => (x.val ≠ 0 ∨ z = 1) ∧
    ∀ t ∈ T, ¬ (x.val = t ∨ x.val = p-t)

private lemma letters_card (p : ℕ) (h : 2 < p) (T : Finset ℕ)
    (hT : T ⊆ Icc 1 ((p-1)/2)) (z : ℕ) (hz : z ≤ 1) :
    (letters p T z).card = p - 1 - 2*T.card + z := by
  have ht : ∀ t ∈ T, 1 ≤ t ∧ t ≤ (p-1)/2 := fun _ ha => mem_Icc.mp (hT ha)
  let neg : ℕ → ℕ := fun t => p-t
  have hi : Set.InjOn neg (↑T : Set ℕ) := by
    intro a ha b hb hab
    have := ht a ha
    have := ht b hb
    dsimp [neg] at hab
    omega
  have hd : Disjoint T (T.image neg) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨b, hbmem, rfl⟩ := mem_image.mp hb
    have hb' := ht b hbmem
    have ha' := ht (neg b) ha
    dsimp [neg] at ha'
    omega
  have hs : T ∪ T.image neg ⊆ Ico (1-z) p := by
    intro a ha
    apply mem_Ico.mpr
    rcases mem_union.mp ha with ha | ha
    · have := ht a ha
      omega
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      have := ht b hb
      dsimp [neg]
      omega
  have he : (letters p T z).image Fin.val = Ico (1-z) p \ (T ∪ T.image neg) := by
    ext a
    simp only [mem_image, letters, mem_filter, mem_univ, true_and, mem_sdiff, mem_Ico,
      mem_union]
    constructor
    · rintro ⟨x, ⟨hx, he⟩, rfl⟩
      refine ⟨⟨by omega, x.isLt⟩, ?_⟩
      rintro (hmem | ⟨t, ht', heq⟩)
      · exact he x.val hmem (.inl rfl)
      · exact he t ht' (.inr heq.symm)
    · rintro ⟨⟨ha, hap⟩, he⟩
      refine ⟨⟨a, hap⟩, ⟨?_, ?_⟩, rfl⟩
      · change a ≠ 0 ∨ z = 1
        omega
      · intro t ht' hbad
        rcases hbad with heq | heq
        · change a = t at heq
          exact he (.inl (heq.symm ▸ ht'))
        · exact he (.inr ⟨t, ht', heq.symm⟩)
  have hcard := card_le_card hT
  rw [Nat.card_Icc] at hcard
  rw [← card_image_of_injective _ Fin.val_injective, he, card_sdiff_of_subset hs,
    Nat.card_Ico, card_union_of_disjoint hd, card_image_of_injOn hi]
  omega

private def omitted (p : ℕ) (J : Finset (Fin 19)) (t : ℕ) :
    Finset (Fin 19 → Fin p) :=
  univ.filter fun w => ¬ ∃ i ∈ J, (w i).val = t ∨ (w i).val = p-t

private def permitted (p : ℕ) (J : Finset (Fin 19)) (z : ℕ) (w : Fin 19 → Fin p) : Prop :=
  ∀ i, (w i).val ≠ 0 ∨ (i ∈ J ∧ z = 1)

private lemma omitted_card (p : ℕ) (h : 2 < p) (J : Finset (Fin 19)) (z : ℕ)
    (hz : z ≤ 1) (T : Finset ℕ) (hT : T ⊆ Icc 1 ((p-1)/2)) :
    ((T.inf (omitted p J)).filter (permitted p J z)).card =
      (p-1)^(19-J.card) * (p-1-2*T.card+z)^J.card := by
  let A : Fin 19 → Finset (Fin p) := fun i =>
    if i ∈ J then letters p T z else letters p ∅ 0
  have he : (T.inf (omitted p J)).filter (permitted p J z) = Fintype.piFinset A := by
    ext w
    simp only [mem_filter, mem_inf, omitted, mem_univ, true_and, Fintype.mem_piFinset,
      permitted]
    constructor
    · rintro ⟨ht, hw⟩ i
      by_cases hi : i ∈ J
      · simp only [A, ite_eq_left hi, letters, mem_filter, mem_univ, true_and]
        exact ⟨(hw i).imp_right And.right, fun t hmem eq => ht t hmem ⟨i, hi, eq⟩⟩
      · simpa [A, hi, letters] using hw i
    · intro hw
      constructor
      · rintro t ht ⟨i, hi, eq⟩
        have hx := hw i
        simp only [A, ite_eq_left hi, letters, mem_filter, mem_univ, true_and] at hx
        exact hx.2 t ht eq
      · intro i
        by_cases hi : i ∈ J
        · have hx := hw i
          simp only [A, ite_eq_left hi, letters, mem_filter, mem_univ, true_and] at hx
          exact hx.1.imp_right fun hz' => ⟨hi, hz'⟩
        · simpa [A, hi, letters] using hw i
  rw [he, Fintype.card_piFinset, ← prod_compl_mul_prod J]
  have h0 : (letters p ∅ 0).card = p-1 := by
    simpa using letters_card p h ∅ (empty_subset _) 0 (by decide)
  congr 1
  · rw [prod_eq_pow_card (b := p-1), card_compl, Fintype.card_fin]
    intro i hi
    simp only [A, ite_eq_right (mem_compl.mp hi), h0]
  · rw [prod_eq_pow_card (b := p-1-2*T.card+z)]
    intro i hi
    simp only [A, ite_eq_left hi, letters_card p h T hT z hz]

theorem count_cover (p : ℕ) (hp : p.Prime) (h : 2 < p) (J : Finset (Fin 19))
    (z : ℕ) (hz : z ≤ 1) :
    ((Finset.univ.filter (fun w : Fin 19 → Fin p =>
      (∀ i, (w i).val ≠ 0 ∨ (i ∈ J ∧ z = 1)) ∧ Cover p J w)).card : ℤ) =
      ((p:ℤ)-1)^(19-J.card) * F p J.card z := by
  let U := Icc 1 ((p-1)/2)
  have hU : U.card = (p-1)/2 := by simp [U]
  have hset : (univ.filter (fun w : Fin 19 → Fin p =>
      (∀ i, (w i).val ≠ 0 ∨ (i ∈ J ∧ z = 1)) ∧ Cover p J w)) =
      (U.inf (fun t => (omitted p J t)ᶜ)).filter (permitted p J z) := by
    ext w
    rw [mem_filter]
    simp only [U, mem_filter, mem_univ, true_and, mem_inf, mem_compl, omitted,
      not_not, mem_Icc, Cover, permitted, and_imp]
    exact and_comm
  have hIE : (((U.inf (fun t => (omitted p J t)ᶜ)).filter (permitted p J z)).card : ℤ) =
      ∑ T ∈ U.powerset, (-1:ℤ)^T.card *
        (((T.inf (omitted p J)).filter (permitted p J z)).card : ℤ) := by
    simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, zsmul_eq_mul,
      Int.cast_id] using
      inclusion_exclusion_sum_inf_compl U (omitted p J)
        (fun w => if permitted p J z w then (1:ℤ) else 0)
  rw [hset, hIE]
  let g : ℕ → ℤ := fun j => (-1:ℤ)^j *
    (((p:ℤ)-1)^(19-J.card) * ((p-1-2*j+z : ℕ) : ℤ)^J.card)
  calc
    _ = ∑ T ∈ U.powerset, g T.card := by
      refine sum_congr rfl ?_
      intro T hT
      rw [omitted_card p h J z hz T (mem_powerset.mp hT)]
      simp only [g, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    _ = _ := by
      rw [sum_powerset, hU]
      unfold F
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j _
      rw [sum_powersetCard j U g, nsmul_eq_mul, hU]
      dsimp [g]
      ac_rfl

end PrimitiveResidues

namespace PrimitiveResidues

open Finset
open scoped Classical

private lemma grid_card {d : ℕ} (E : Finset (Fin 19))
    (P : Fin 19 → Fin d → Prop) (a b : ℕ)
    (ha : ∀ i ∈ E, (univ.filter (P i)).card = a)
    (hb : ∀ i ∉ E, (univ.filter (P i)).card = b) :
    ((univ.filter (fun w : Fin 19 → Fin d => ∀ i, P i (w i))).card : ℤ) =
      (a : ℤ)^E.card * (b : ℤ)^(19-E.card) := by
  have he : univ.filter (fun w : Fin 19 → Fin d => ∀ i, P i (w i)) =
      Fintype.piFinset (fun i => univ.filter (P i)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset, ← prod_mul_prod_compl E,
    prod_eq_pow_card (b := a) ha,
    prod_eq_pow_card (b := b) (fun i hi => hb i (mem_compl.mp hi)),
    card_compl, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

theorem count_nozero (p : ℕ) (hp : 0 < p) (J : Finset (Fin 19)) :
    ((Finset.univ.filter (fun w : Fin 19 → Fin p =>
      ∀ i ∈ J, (w i).val ≠ 0)).card : ℤ) =
      ((p:ℤ)-1)^J.card * (p:ℤ)^(19-J.card) := by
  let z : Fin p := ⟨0, hp⟩
  have hne : univ.filter (fun x : Fin p => x.val ≠ 0) = univ.erase z := by
    ext x
    simp [Fin.ext_iff, z]
  have hg := grid_card J (fun i (x : Fin p) => i ∈ J → x.val ≠ 0) (p-1) p
    (fun i hi => by simp [hi, hne, card_erase_of_mem (mem_univ z)])
    (fun i hi => by simp [hi])
  simp only [Nat.cast_sub hp, Nat.cast_one] at hg
  refine Eq.trans ?_ hg
  apply congrArg (fun t : Finset (Fin 19 → Fin p) => (t.card : ℤ))
  ext w
  simp only [mem_filter]

private lemma count_diff {α : Type} [DecidableEq α] (T S : Finset α) (h : S ⊆ T) :
    ((T \ S).card : ℤ) = (T.card : ℤ) - (S.card : ℤ) := by
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

private lemma grid_zero {d : ℕ} (E : Finset (Fin 19))
    (P : Fin 19 → Fin d → Prop) (a b c : ℕ)
    (ha : ∀ i ∈ E, (univ.filter (P i)).card = a)
    (hc : ∀ i ∈ E, (univ.filter (fun x => P i x ∧ x.val ≠ 0)).card = c)
    (hb : ∀ i ∉ E, (univ.filter (P i)).card = b)
    (hb' : ∀ i ∉ E, (univ.filter (fun x => P i x ∧ x.val ≠ 0)).card = b) :
    ((univ.filter (fun w : Fin 19 → Fin d =>
      (∃ i, (w i).val = 0) ∧ ∀ i, P i (w i))).card : ℤ) =
      (a : ℤ)^E.card * (b : ℤ)^(19-E.card) -
        (c : ℤ)^E.card * (b : ℤ)^(19-E.card) := by
  let T := univ.filter (fun w : Fin 19 → Fin d => ∀ i, P i (w i))
  let S := univ.filter (fun w : Fin 19 → Fin d => ∀ i, P i (w i) ∧ (w i).val ≠ 0)
  have h : S ⊆ T := fun w hw =>
    mem_filter.mpr ⟨mem_univ _, fun i => ((mem_filter.mp hw).2 i).1⟩
  have he : univ.filter (fun w : Fin 19 → Fin d =>
      (∃ i, (w i).val = 0) ∧ ∀ i, P i (w i)) = T \ S := by
    ext w
    simp [T, S, forall_and, not_and]
    exact ⟨fun ⟨hz, hw⟩ => ⟨hw, fun _ => hz⟩, fun ⟨hw, hz⟩ => ⟨hz hw, hw⟩⟩
  rw [he, count_diff T S h]
  congr 1
  · exact grid_card E P a b ha hb
  · have hg := grid_card E (fun i x => P i x ∧ x.val ≠ 0) c b
      (fun i hi => by
        refine Eq.trans ?_ (hc i hi)
        apply congrArg Finset.card
        ext x
        simp only [mem_filter])
      (fun i hi => by
        refine Eq.trans ?_ (hb' i hi)
        apply congrArg Finset.card
        ext x
        simp only [mem_filter])
    refine Eq.trans ?_ hg
    apply congrArg (fun t : Finset (Fin 19 → Fin d) => (t.card : ℤ))
    ext w
    simp only [S, mem_filter]

theorem count_even (E : Finset (Fin 19)) :
    ((Finset.univ.filter (EvenBlock E)).card : ℤ) =
      8^(19-E.card) * (8^E.card - 7^E.card) := by
  have hg := grid_zero E (fun i (x : Fin 16) => i ∈ E ↔ 2 ∣ x.val) 8 8 7
    (fun i hi => by simp only [hi, true_iff]; decide)
    (fun i hi => by simp only [hi, true_iff]; decide)
    (fun i hi => by simp only [hi, false_iff]; decide)
    (fun i hi => by simp only [hi, false_iff]; decide)
  rw [mul_comm, sub_mul]
  simp only [Nat.cast_ofNat] at hg
  refine Eq.trans ?_ hg
  apply congrArg (fun t : Finset (Fin 19 → Fin 16) => (t.card : ℤ))
  ext w
  simp only [EvenBlock, mem_filter]

private lemma grid_const {d : ℕ} (hd : 0 < d) (P : Fin d → Prop) (a : ℕ)
    (h0 : P ⟨0, hd⟩) (ha : (univ.filter P).card = a) :
    ((univ.filter (fun w : Fin 19 → Fin d =>
      (∃ i, (w i).val = 0) ∧ ∀ i, P (w i))).card : ℤ) =
      (a : ℤ)^19 - ((a : ℤ)-1)^19 := by
  let z : Fin d := ⟨0, hd⟩
  have hz : z ∈ univ.filter P := mem_filter.mpr ⟨mem_univ _, h0⟩
  have hpos : 0 < a := ha ▸ card_pos.mpr ⟨z, hz⟩
  have he : univ.filter (fun x => P x ∧ x.val ≠ 0) = (univ.filter P).erase z := by
    ext x
    simp [Fin.ext_iff, z, and_comm]
  have hg := grid_zero univ (fun _ => P) a 1 (a-1)
    (fun _ _ => ha) (fun _ _ => by rw [he, card_erase_of_mem hz, ha])
    (fun i hi => (hi (mem_univ i)).elim) (fun i hi => (hi (mem_univ i)).elim)
  simpa [Nat.cast_sub hpos] using hg

theorem count_basic (p d : ℕ) (hp : 0 < p) (hd : 0 < d) (hpd : p ∣ d) :
    ((Finset.univ.filter (Basic p d)).card : ℤ) = B p d := by
  have mp : p * (d / p) = d := Nat.mul_div_cancel' hpd
  let f : Fin (d/p) → Fin d := fun i =>
    ⟨p*i.val, (Nat.mul_lt_mul_of_pos_left i.isLt hp).trans_eq mp⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Fin.val hij))
  have hf : univ.filter (fun x : Fin d => p ∣ x.val) = univ.image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨k, hk⟩
      have hlt : p*k < p*(d/p) := by rw [mp, ← hk]; exact x.isLt
      exact ⟨⟨k, Nat.lt_of_mul_lt_mul_left hlt⟩, Fin.ext hk.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
  have hc := grid_const hd (fun x => p ∣ x.val) (d / p) (dvd_zero _)
    (by
      trans (univ.image f).card
      · apply congrArg Finset.card
        rw [← hf]
        ext x
        simp only [mem_filter]
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
  have ht := grid_const hd (fun _ => True) d trivial (by simp)
  let T := univ.filter (fun w : Fin 19 → Fin d => ∃ i, (w i).val = 0)
  let S := univ.filter (fun w : Fin 19 → Fin d =>
    (∃ i, (w i).val = 0) ∧ ∀ i, p ∣ (w i).val)
  have h : S ⊆ T := fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1⟩
  have he : univ.filter (Basic p d) = T \ S := by
    ext w
    simp only [Basic, S, T, mem_filter, mem_univ, true_and, mem_sdiff, not_and, not_forall]
    exact ⟨fun ⟨hz, hw⟩ => ⟨hz, fun _ => hw⟩, fun ⟨hz, hw⟩ => ⟨hz, hw hz⟩⟩
  have ht' : (T.card : ℤ) = (d : ℤ)^19 - ((d : ℤ)-1)^19 := by
    refine Eq.trans ?_ ht
    apply congrArg (fun t : Finset (Fin 19 → Fin d) => (t.card : ℤ))
    ext w
    simp [T]
  have hc' : (S.card : ℤ) = ((d / p : ℕ) : ℤ)^19 - (((d / p : ℕ) : ℤ)-1)^19 := by
    refine Eq.trans ?_ hc
    apply congrArg (fun t : Finset (Fin 19 → Fin d) => (t.card : ℤ))
    ext w
    simp only [S, mem_filter]
  rw [he, count_diff T S h, ht', hc']
  unfold B
  omega

end PrimitiveResidues

namespace PrimitiveResidues

open Finset
open scoped Classical

private lemma count_indicator {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma basic_nonzero (p : ℕ) (w : Fin 19 → Fin p) :
    Basic p p w ↔ (∃ i, (w i).val = 0) ∧ (∃ i, (w i).val ≠ 0) := by
  refine and_congr_right fun _ => exists_congr fun i => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (w i).isLt]

theorem count_big (p : ℕ) (hp : p.Prime) (h : 2 < p) :
    ((Finset.univ.filter (BigBlock p)).card : ℤ) = B p p + F p 19 0 := by
  have hc := count_cover p hp h univ 0 (by decide)
  rw [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at hc
  rw [← count_basic p p hp.pos hp.pos (dvd_refl p), ← hc]
  simp only [count_indicator, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  by_cases hz : ∃ i, (w i).val = 0
  · have hn : ¬ (∀ i, (w i).val ≠ 0) := fun H => hz.elim fun i hi => H i hi
    simp [BigBlock, basic_nonzero, hz, hn]
  · have hn : ∀ i, (w i).val ≠ 0 := not_exists.mp hz
    simp [BigBlock, basic_nonzero, hn]

private noncomputable def flag (P : Prop) : ℤ := if P then 1 else 0

private lemma sum_flags {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℤ) = ∑ x, flag (P x) := by
  rw [count_indicator]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : P x <;> simp [flag, h]

private lemma pair_flags (N A X C : Prop) (hna : N → A) (hax : A → X) :
    flag ((¬N ∧ X) ∧ (¬A ∨ C)) =
    flag (¬N ∧ X) - (flag A - flag N - flag (A ∧ C) + flag (N ∧ C)) := by
  by_cases ha : A
  · by_cases hn : N
    · simp [flag, hn, ha]
    · by_cases hc : C <;> simp [flag, hn, ha, hax ha, hc]
  · simp [flag, ha, mt hna ha]

theorem count_pair (p : ℕ) (hp : p.Prime) (h : 2 < p) (E : Finset (Fin 19))
    (he : 0 < E.card) (he' : E.card < 19) :
    ((Finset.univ.filter (PairBlock p E)).card : ℤ) =
      B p p - ((p:ℤ)-1)^E.card * ((p:ℤ)^(19-E.card) - ((p:ℤ)-1)^(19-E.card) -
        F p (19-E.card) 1 + F p (19-E.card) 0) := by
  have h0 := count_cover p hp h Eᶜ 0 (by decide)
  have h1 := count_cover p hp h Eᶜ 1 (by decide)
  have hN := count_nozero p hp.pos univ
  have hE : 19 - (19 - E.card) = E.card := by omega
  rw [card_compl, Fintype.card_fin, hE] at h0 h1
  rw [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one] at hN
  rw [mul_add, mul_sub, mul_sub, ← pow_add, Nat.add_sub_of_le he'.le,
    ← count_basic p p hp.pos hp.pos (dvd_refl p), ← count_nozero p hp.pos E,
    ← hN, ← h0, ← h1]
  simp only [sum_flags, ← sum_add_distrib, ← sum_sub_distrib, and_true]
  refine sum_congr rfl ?_
  intro w _
  have hnone : (∀ i, (w i).val ≠ 0 ∨ (i ∈ Eᶜ ∧ 0 = 1)) ↔
      ∀ i, (w i).val ≠ 0 := by simp
  have hsome : (∀ i, (w i).val ≠ 0 ∨ i ∈ Eᶜ) ↔
      ∀ i ∈ E, (w i).val ≠ 0 := by
    constructor
    · intro H i hi
      exact (H i).resolve_right fun hi' => mem_compl.mp hi' hi
    · intro H i
      by_cases hi : i ∈ E
      · exact .inl (H i hi)
      · exact .inr (mem_compl.mpr hi)
  have hzero : (∃ i, (w i).val = 0) ↔ ¬ ∀ i, (w i).val ≠ 0 := by simp
  have hzeroE : (∃ i ∈ E, (w i).val = 0) ↔ ¬ ∀ i ∈ E, (w i).val ≠ 0 := by simp
  have hall : (∀ i ∈ univ, (w i).val ≠ 0) ↔ ∀ i, (w i).val ≠ 0 := by simp
  unfold PairBlock
  rw [basic_nonzero, hzero, hzeroE, hnone, hsome, hall]
  obtain ⟨i, hi⟩ := card_pos.mp he
  exact pair_flags _ _ _ _ (fun hN i _ => hN i) (fun ha => ⟨i, ha i hi⟩)

end PrimitiveResidues

namespace PrimitiveResidues

def moduli : Finset ℕ := {16, 9, 5, 7, 23, 29, 31, 37, 11, 13, 17, 19}
def paired : Finset ℕ := {11,13,17,19}
def big : Finset ℕ := {23,29,31,37}
def ds : Finset ℕ := {5,7,9,11,13,16,17,19,23,29,31,37,22,26,34,38}
def q (d : ℕ) : ℕ := if d = 16 then 2 else if d = 9 then 3 else d
def M : ℕ := 178097715235440

theorem modulus : M = ∏ d ∈ moduli, d := by
  simp [moduli, M]

theorem positive : ∀ d ∈ moduli, 0 < d := by
  decide

theorem coprime : ∀ a ∈ moduli, ∀ b ∈ moduli, a ≠ b → Nat.Coprime a b := by
  decide

theorem prime_iff (p : ℕ) : p.Prime ∧ p ∣ M ↔ ∃ d ∈ moduli, q d = p := by
  constructor
  · rintro ⟨hp, hd⟩
    have hm : M = 2 * (2 * (2 * (2 * (3 * (3 * (5 * (7 * (23 * (29 * (31 * (37 * (11 * (13 * (17 * 19)))))))))))))) := by
      decide
    rw [hm] at hd
    simp only [hp.dvd_mul] at hd
    have eqp : ∀ {x : ℕ}, p ∣ x → x.Prime → p = x :=
      fun h hx => (Nat.prime_dvd_prime_iff_eq hp hx).mp h
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
    all_goals
      obtain rfl := eqp hd (by decide)
      decide
  · rintro ⟨d, hd, rfl⟩
    exact (show ∀ a ∈ moduli, (q a).Prime ∧ q a ∣ M by decide) d hd

end PrimitiveResidues

namespace PrimitiveResidues

def Piece (E : Finset (Fin 19)) (d : ℕ) (w : Fin 19 → Fin d) : Prop :=
  if d = 16 then (∃ i, (w i).val = 0) ∧ (∀ i, i ∈ E ↔ 2 ∣ (w i).val)
  else if d ∈ big then BigBlock d w
  else if d ∈ paired then PairBlock d E w
  else Basic (q d) d w

theorem red_dvd (p d : ℕ) (hd : 0 < d) (h : p ∣ d) (x : Fin 19 → ℕ) (i : Fin 19) :
    p ∣ (red d hd x i).val ↔ p ∣ x i := by
  change p ∣ x i % d ↔ p ∣ x i
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ h]

theorem red_zero (d : ℕ) (hd : 0 < d) (x : Fin 19 → ℕ) (i : Fin 19) :
    (red d hd x i).val = 0 ↔ d ∣ x i :=
  (Nat.dvd_iff_mod_eq_zero).symm

theorem parity (E : Finset (Fin 19)) (x : Fin 19 → ℕ) :
    Piece E 16 (red 16 (by decide) x) ↔
    Fails 16 x ∧ (∀ i, i ∈ E ↔ 2 ∣ x i) := by
  rw [Piece, ite_eq_left rfl, low_test 16 x (by decide) (by decide)]
  simp only [red_zero, red_dvd 2 16 _ (by decide)]

theorem component (E : Finset (Fin 19)) (x : Fin 19 → ℕ) (hE : E.card < 19)
    (hpar : ∀ i, i ∈ E ↔ 2 ∣ x i) (d : ℕ) (hd : d ∈ moduli) :
    Piece E d (red d (positive d hd) x) ↔
      (∃ i, ¬ q d ∣ x i) ∧ Fails d x ∧ (d ∈ paired → Fails (2*d) x) := by
  have hq : q d ∣ d := (by decide : ∀ k ∈ moduli, q k ∣ k) d hd
  by_cases h16 : d = 16
  · subst d
    have ho : ∃ i, ¬ 2 ∣ x i := by
      by_contra! hall
      have hu : E = Finset.univ := Finset.eq_univ_of_forall fun i => (hpar i).mpr (hall i)
      simp [hu] at hE
    rw [parity]
    change (_ ∧ _) ↔ (∃ i, ¬ 2 ∣ x i) ∧ _ ∧ _
    have hnot : 16 ∉ paired := by decide
    simp only [ho, hpar, hnot, iff_self, implies_true, true_and, and_true, false_implies]
  rw [Piece, ite_eq_right h16]
  by_cases hb : d ∈ big
  · obtain ⟨hp, hl, hu, eq, hn⟩ :=
      (by decide : ∀ k ∈ big, Nat.Prime k ∧ 20 < k ∧ k < 40 ∧ q k = k ∧ k ∉ paired) d hb
    rw [ite_eq_left hb, BigBlock, eq, big_test d x hp hl hu]
    simp only [ne_eq, red_zero, hn, false_implies, and_true]
    exact and_comm
  rw [ite_eq_right hb]
  have hl := (by decide : ∀ k ∈ moduli, 1 < k) d hd
  have hu := (by decide : ∀ k ∈ moduli, k ∉ big → k < 20) d hd hb
  rw [low_test d x hl hu]
  by_cases hp : d ∈ paired
  · obtain ⟨hpr, htt, eq⟩ :=
      (by decide : ∀ k ∈ paired, Nat.Prime k ∧ 10 < k ∧ q k = k) d hp
    rw [ite_eq_left hp, PairBlock, Basic, eq, pair_test d x E hpr htt hu hpar]
    simp only [red_zero, red_dvd d d _ (dvd_refl d), hp, true_implies]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  rw [ite_eq_right hp, Basic]
  simp only [red_zero, red_dvd (q d) d _ hq, hp, false_implies, and_true]
  exact and_comm

theorem decompose (E : Finset (Fin 19)) (x : Fin 19 → ℕ) (hE : E.card < 19) :
    (((∀ p : ℕ, p.Prime → p ∣ M → ∃ i, ¬ p ∣ x i) ∧ ∀ d ∈ ds, Fails d x) ∧
       ∀ i, i ∈ E ↔ 2 ∣ x i) ↔
    ∀ d, ∀ hd : d ∈ moduli, Piece E d (red d (positive d hd) x) := by
  constructor
  · rintro ⟨⟨hpr, hds⟩, he⟩ d hd
    obtain ⟨hp, hm⟩ := (prime_iff (q d)).mpr ⟨d, hd, rfl⟩
    exact (component E x hE he d hd).mpr
      ⟨hpr _ hp hm, hds _ ((by decide : ∀ k ∈ moduli, k ∈ ds) d hd),
       fun h => hds _ ((by decide : ∀ k ∈ paired, 2*k ∈ ds) d h)⟩
  intro hw
  have he := ((parity E x).mp (hw 16 (by decide))).2
  have hc (d : ℕ) (hd : d ∈ moduli) := (component E x hE he d hd).mp (hw d hd)
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro p hp hpm
    obtain ⟨d, hd, rfl⟩ := (prime_iff p).mp ⟨hp,hpm⟩
    exact (hc d hd).1
  · intro k hk
    rcases (by decide : ∀ j ∈ ds, j ∈ moduli ∨ ∃ d ∈ paired, j = 2*d) k hk with h|⟨d, h, rfl⟩
    · exact (hc k h).2.1
    · exact (hc d ((by decide : ∀ j ∈ paired, j ∈ moduli) d h)).2.2 h

end PrimitiveResidues

namespace PrimitiveResidues
open scoped Classical

theorem splitProduct (f : ℕ → ℤ) :
    (∏ d ∈ moduli, f d) =
      f 16 * f 9 * f 5 * f 7 * (∏ p ∈ big, f p) * (∏ p ∈ paired, f p) := by
  simp [moduli, big, paired, mul_assoc]

theorem count_pieces (E : Finset (Fin 19)) (he : 0 < E.card) (he' : E.card < 19) :
    (∏ d ∈ moduli, ((Finset.univ.filter (Piece E d)).card : ℤ)) =
      8^(19-E.card) * (8^E.card - 7^E.card) * B 3 9 * B 5 5 * B 7 7 *
      (∏ p ∈ big, (B p p + F p 19 0)) *
      (∏ p ∈ paired, (B p p - ((p : ℤ)-1)^E.card *
        ((p : ℤ)^(19-E.card) - ((p : ℤ)-1)^(19-E.card) -
        F p (19-E.card) 1 + F p (19-E.card) 0))) := by
  rw [splitProduct]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_) ?_) ?_
  · exact count_even E
  · exact count_basic 3 9 (by decide) (by decide) (by decide)
  · exact count_basic 5 5 (by decide) (by decide) (by decide)
  · exact count_basic 7 7 (by decide) (by decide) (by decide)
  · refine Finset.prod_congr rfl ?_
    intro p hp
    obtain ⟨hpr, hl, hn⟩ := (by decide : ∀ d ∈ big, Nat.Prime d ∧ 2 < d ∧ d ≠ 16) p hp
    have hP : Piece E p = BigBlock p := by
      funext w
      rw [Piece, ite_eq_right hn, ite_eq_left hp]
    rw [hP]
    exact count_big p hpr hl
  · refine Finset.prod_congr rfl ?_
    intro p hp
    obtain ⟨hpr, hl, hn, hb⟩ :=
      (by decide : ∀ d ∈ paired, Nat.Prime d ∧ 2 < d ∧ d ≠ 16 ∧ d ∉ big) p hp
    have hP : Piece E p = PairBlock p E := by
      funext w
      rw [Piece, ite_eq_right hn, ite_eq_right hb, ite_eq_left hp]
    rw [hP]
    exact count_pair p hpr hl E he he'

end PrimitiveResidues

open PrimitiveResidues

theorem Conjectures.LonelyRunner.PrimitiveResidueFailureCount : (by
  classical
  exact
    let M : ℕ := 178097715235440
    let ds : Finset ℕ := {5,7,9,11,13,16,17,19,23,29,31,37,22,26,34,38}
    let big : Finset ℕ := {23,29,31,37}
    let paired : Finset ℕ := {11,13,17,19}
    let B : ℕ → ℕ → ℤ := fun p d =>
      (d : ℤ)^19 - ((d : ℤ)-1)^19 - ((d / p : ℕ) : ℤ)^19 + (((d / p : ℕ) : ℤ)-1)^19
    let F : ℕ → ℕ → ℕ → ℤ := fun p n z =>
      let s := (p - 1) / 2
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℤ)^j * (Nat.choose s j : ℤ) * (((p - 1 - 2 * j + z : ℕ) : ℤ)^n)
    let Bad : (Fin 19 → Fin M) → Prop := fun v =>
      (∀ p : ℕ, p.Prime → p ∣ M → ∃ i, ¬ p ∣ (v i).val) ∧
      ∀ d ∈ ds, ∀ a : ℕ, 0 < a → a < d → Nat.Coprime a d →
        ∃ i, let r := a * (v i).val % d
             20 * min r (d - r) < d
    ∀ E : Finset (Fin 19), 0 < E.card → E.card < 19 →
      let e := E.card
      let o := 19 - e
      let X : Finset (Fin 19 → Fin M) := Finset.univ.filter (fun v =>
        Bad v ∧ ∀ i, (i ∈ E ↔ 2 ∣ (v i).val))
      (X.card : ℤ) =
        8^o * (8^e - 7^e) * B 3 9 * B 5 5 * B 7 7 *
        (∏ p ∈ big, (B p p + F p 19 0)) *
        (∏ p ∈ paired, (B p p - ((p : ℤ)-1)^e *
          ((p : ℤ)^o - ((p : ℤ)-1)^o - F p o 1 + F p o 0)))) := by
  classical
  intro M ds big paired B F Bad E he he' e o X
  let A := fun v : Fin 19 → Fin M => Bad v ∧ ∀ i, i ∈ E ↔ 2 ∣ (v i).val
  have hc := crt_count moduli M modulus positive coprime (Piece E) A
    (fun v => decompose E (fun i => (v i).val) he')
  refine Eq.trans ?_ (hc.trans (count_pieces E he he'))
  apply congrArg (fun s : Finset (Fin 19 → Fin M) => (s.card : ℤ))
  ext v
  simp only [X, A, Finset.mem_filter]
