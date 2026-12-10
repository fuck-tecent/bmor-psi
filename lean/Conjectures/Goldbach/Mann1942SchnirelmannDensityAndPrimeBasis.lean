import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes

open Finset

namespace Conjectures.Goldbach.Mann1942SchnirelmannDensityAndPrimeBasisAux

def cnt (S : Finset ℕ) (m : ℕ) : ℕ := ((Finset.Icc 1 m).filter (fun x => x ∈ S)).card

lemma exists_least (p : ℕ → Prop) (h : ∃ x, p x) : ∃ x, p x ∧ ∀ y, y < x → ¬ p y := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun y hy => Nat.find_min h hy⟩

lemma cnt_le_of_imp (S T : Finset ℕ) (m m' : ℕ) (hm : m ≤ m')
    (h : ∀ x, 1 ≤ x → x ≤ m → x ∈ S → x ∈ T) : cnt S m ≤ cnt T m' := by
  unfold cnt
  apply Finset.card_le_card
  intro x hx
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans hm⟩, h x hx.1.1 hx.1.2 hx.2⟩

lemma cnt_zero (S : Finset ℕ) : cnt S 0 = 0 := by simp [cnt]

lemma cnt_eq_zero (S : Finset ℕ) (m : ℕ) (h : ∀ x, 1 ≤ x → x ≤ m → x ∉ S) : cnt S m = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rw [mem_Icc] at hx
  exact h x hx.1 hx.2

lemma cnt_three (S : Finset ℕ) (z r : ℕ) (hz : 1 ≤ z) (hzS : z ∈ S)
    (h : ∀ a ∈ S, 1 ≤ a → a ≤ r → z + a ∈ S) :
    cnt S (z - 1) + 1 + cnt S r ≤ cnt S (z + r) := by
  unfold cnt
  have hc3 : (((Finset.Icc 1 r).filter (fun x => x ∈ S)).image (fun a => z + a)).card =
      ((Finset.Icc 1 r).filter (fun x => x ∈ S)).card :=
    Finset.card_image_of_injective _ (add_right_injective z)
  have hd12 : Disjoint ((Finset.Icc 1 (z - 1)).filter (fun x => x ∈ S)) {z} := by
    rw [Finset.disjoint_singleton_right]
    intro hz'
    simp only [mem_filter, mem_Icc] at hz'
    omega
  have hd123 : Disjoint (((Finset.Icc 1 (z - 1)).filter (fun x => x ∈ S)) ∪ {z})
      (((Finset.Icc 1 r).filter (fun x => x ∈ S)).image (fun a => z + a)) := by
    rw [Finset.disjoint_left]
    intro x hx hx3
    simp only [mem_image, mem_filter, mem_Icc] at hx3
    obtain ⟨a, ⟨⟨ha1, _⟩, _⟩, rfl⟩ := hx3
    rw [mem_union, mem_singleton] at hx
    rcases hx with hx | hx
    · simp only [mem_filter, mem_Icc] at hx
      omega
    · omega
  have hsub : (((Finset.Icc 1 (z - 1)).filter (fun x => x ∈ S)) ∪ {z}) ∪
      (((Finset.Icc 1 r).filter (fun x => x ∈ S)).image (fun a => z + a)) ⊆
      (Finset.Icc 1 (z + r)).filter (fun x => x ∈ S) := by
    intro x hx
    rw [mem_union, mem_union, mem_singleton] at hx
    simp only [mem_filter, mem_Icc]
    rcases hx with (hx | hx) | hx
    · simp only [mem_filter, mem_Icc] at hx
      exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
    · rw [hx]
      exact ⟨⟨hz, by omega⟩, hzS⟩
    · simp only [mem_image, mem_filter, mem_Icc] at hx
      obtain ⟨a, ⟨⟨ha1, ha2⟩, haS⟩, rfl⟩ := hx
      exact ⟨⟨by omega, by omega⟩, h a haS ha1 ha2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_singleton, hc3] at hle
  exact hle

lemma transfer (A B : Finset ℕ) (e n m t : ℕ) (htm : t ≤ m)
    (hall : ∀ b ∈ B, e + b ≤ n → e + b ∉ A → b ≤ t → e + b ≤ m) :
    cnt A m + cnt B t ≤
      cnt (A ∪ (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b)) m +
      cnt (B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A))) m := by
  unfold cnt
  have hsplit : ((Finset.Icc 1 t).filter (fun x => x ∈ B)).card =
      ((Finset.Icc 1 t).filter
        (fun x => x ∈ B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A)))).card +
      ((Finset.Icc 1 t).filter
        (fun x => x ∈ B.filter (fun b => e + b ≤ n ∧ e + b ∉ A))).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter, mem_Icc]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter] at hx hx'
      exact hx.2.2 hx'.2.2
  have hmono : ((Finset.Icc 1 t).filter
        (fun x => x ∈ B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A)))).card ≤
      ((Finset.Icc 1 m).filter
        (fun x => x ∈ B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A)))).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have hA' : ((Finset.Icc 1 m).filter (fun x => x ∈ A)).card +
      ((Finset.Icc 1 t).filter
        (fun x => x ∈ B.filter (fun b => e + b ≤ n ∧ e + b ∉ A))).card ≤
      ((Finset.Icc 1 m).filter (fun x => x ∈ A ∪
        (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b))).card := by
    have hc : (((Finset.Icc 1 t).filter
        (fun x => x ∈ B.filter (fun b => e + b ≤ n ∧ e + b ∉ A))).image (fun b => e + b)).card =
        ((Finset.Icc 1 t).filter
        (fun x => x ∈ B.filter (fun b => e + b ≤ n ∧ e + b ∉ A))).card :=
      Finset.card_image_of_injective _ (add_right_injective e)
    rw [← hc, ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro x hx
      rw [mem_union] at hx
      simp only [mem_filter, mem_Icc, mem_union]
      rcases hx with hx | hx
      · simp only [mem_filter, mem_Icc] at hx
        exact ⟨hx.1, Or.inl hx.2⟩
      · rw [mem_image] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        rw [mem_filter, mem_Icc] at hb
        have hb2 := hb.2
        rw [mem_filter] at hb2
        exact ⟨⟨by omega, hall b hb2.1 hb2.2.1 hb2.2.2 hb.1.2⟩,
          Or.inr (mem_image.mpr ⟨b, hb.2, rfl⟩)⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_filter] at hx
      rw [mem_image] at hx'
      obtain ⟨b, hb, rfl⟩ := hx'
      rw [mem_filter, mem_filter] at hb
      exact hb.2.2.2 hx.2
  omega

theorem mann_core (γ : ℝ) (hγ : γ ≤ 1) : ∀ n : ℕ, ∀ k : ℕ, ∀ A B C : Finset ℕ, cnt B n = k →
    0 ∈ A → 0 ∈ B → (∀ m : ℕ, 1 ≤ m → m ≤ n → γ * (m : ℝ) ≤ (cnt A m : ℝ) + (cnt B m : ℝ)) →
    (∀ a ∈ A, ∀ b ∈ B, a + b ≤ n → a + b ∈ C) → γ * (n : ℝ) ≤ (cnt C n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro A B C hk h0A h0B H hC
  have hAC : cnt A n ≤ cnt C n := cnt_le_of_imp A C n n le_rfl (fun x _ hx hxA => by
    have h1 := hC x hxA 0 h0B (by omega)
    rwa [add_zero] at h1)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp
  have key : ∀ r : ℕ, r < n → (∀ a ∈ A, ∀ b ∈ B, a + b ≤ r → a + b ∈ A) →
      γ * (r : ℝ) ≤ (cnt A r : ℝ) := by
    intro r hr hcl
    exact IHn r hr (cnt B r) A B A rfl h0A h0B (fun m hm1 hmr => H m hm1 (by omega)) hcl
  by_cases hclosed : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ n → a + b ∈ A
  · by_cases hB0 : cnt B n = 0
    · have h1 := H n hnpos le_rfl
      rw [hB0, Nat.cast_zero, add_zero] at h1
      have h2 : (cnt A n : ℝ) ≤ (cnt C n : ℝ) := by exact_mod_cast hAC
      linarith
    · have hex : ∃ b, 1 ≤ b ∧ b ≤ n ∧ b ∈ B := by
        by_contra hne
        apply hB0
        apply cnt_eq_zero
        intro x hx1 hxn hxB
        exact hne ⟨x, hx1, hxn, hxB⟩
      obtain ⟨b₁, ⟨hb1, hbn, hbB⟩, hmin⟩ := exists_least _ hex
      have hcB : cnt B (b₁ - 1) = 0 := by
        apply cnt_eq_zero
        intro x hx1 hxb hxB
        exact hmin x (by omega) ⟨hx1, by omega, hxB⟩
      have hi : γ * ((b₁ - 1 : ℕ) : ℝ) ≤ (cnt A (b₁ - 1) : ℝ) := by
        rcases Nat.eq_or_lt_of_le hb1 with h1 | h1
        · rw [← h1]
          simp
        · have h2 := H (b₁ - 1) (by omega) (by omega)
          rw [hcB, Nat.cast_zero, add_zero] at h2
          exact h2
      have hii : γ * ((n - b₁ : ℕ) : ℝ) ≤ (cnt A (n - b₁) : ℝ) :=
        key (n - b₁) (by omega) (fun a ha b hb hab => hclosed a ha b hb (by omega))
      have hb₁A : b₁ ∈ A := by
        have h1 := hclosed 0 h0A b₁ hbB (by omega)
        rwa [zero_add] at h1
      have hiii := cnt_three A b₁ (n - b₁) hb1 hb₁A (fun a ha _ har => by
        have h1 := hclosed a ha b₁ hbB (by omega)
        rwa [add_comm] at h1)
      rw [show b₁ + (n - b₁) = n by omega] at hiii
      have hiiiR : (cnt A (b₁ - 1) : ℝ) + 1 + (cnt A (n - b₁) : ℝ) ≤ (cnt C n : ℝ) := by
        exact_mod_cast hiii.trans hAC
      have hcast : (n : ℝ) = ((b₁ - 1 : ℕ) : ℝ) + 1 + ((n - b₁ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hb1, Nat.cast_sub hbn]
        push_cast
        ring
      have hexp : γ * (((b₁ - 1 : ℕ) : ℝ) + 1 + ((n - b₁ : ℕ) : ℝ)) =
          γ * ((b₁ - 1 : ℕ) : ℝ) + γ + γ * ((n - b₁ : ℕ) : ℝ) := by ring
      rw [hcast, hexp]
      linarith
  · have hex : ∃ a, a ∈ A ∧ ∃ b ∈ B, a + b ≤ n ∧ a + b ∉ A := by
      by_contra hne
      apply hclosed
      intro a ha b hb hab
      by_contra hnot
      exact hne ⟨a, ha, b, hb, hab, hnot⟩
    obtain ⟨e, ⟨heA, b₀, hb₀B, hb₀n, hb₀A⟩, hemin⟩ := exists_least _ hex
    have hbelow : ∀ a ∈ A, a < e → ∀ b ∈ B, a + b ≤ n → a + b ∈ A := by
      intro a ha hae b hb hab
      by_contra hnot
      exact hemin a hae ⟨ha, b, hb, hab, hnot⟩
    have hb₀pos : 1 ≤ b₀ := by
      rcases Nat.eq_zero_or_pos b₀ with h | h
      · rw [h, add_zero] at hb₀A
        exact absurd heA hb₀A
      · exact h
    have hlt : cnt (B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A))) n < k := by
      rw [← hk]
      unfold cnt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b₀, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨hb₀pos, by omega⟩, hb₀B⟩
        · intro hmem
          rw [mem_filter, mem_filter] at hmem
          exact hmem.2.2 ⟨hb₀n, hb₀A⟩
      · intro x hx
        rw [mem_filter, mem_filter] at hx
        rw [mem_filter]
        exact ⟨hx.1, hx.2.1⟩
    have h0A' : 0 ∈ A ∪ (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b) :=
      mem_union_left _ h0A
    have h0B' : 0 ∈ B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A)) := by
      rw [mem_filter]
      refine ⟨h0B, ?_⟩
      rintro ⟨_, h2⟩
      rw [add_zero] at h2
      exact h2 heA
    have hC' : ∀ a ∈ A ∪ (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b),
        ∀ b ∈ B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A)), a + b ≤ n → a + b ∈ C := by
      intro a ha b hb hab
      rw [mem_filter] at hb
      rw [mem_union] at ha
      rcases ha with ha | ha
      · exact hC a ha b hb.1 hab
      · obtain ⟨b'', hb'', rfl⟩ := mem_image.mp ha
        rw [mem_filter] at hb''
        have heb : e + b ∈ A := by
          by_contra hnot
          exact hb.2 ⟨by omega, hnot⟩
        have h1 := hC (e + b) heb b'' hb''.1 (by omega)
        rwa [show e + b + b'' = e + b'' + b by ring] at h1
    have hH' : ∀ m : ℕ, 1 ≤ m → m ≤ n → γ * (m : ℝ) ≤
        (cnt (A ∪ (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b)) m : ℝ) +
        (cnt (B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A))) m : ℝ) := by
      intro m hm1 hmn
      by_cases hL : ∃ z, (z ∈ B ∧ e + z ≤ n ∧ e + z ∉ A) ∧ m < e + z ∧ z ≤ m
      · obtain ⟨z, ⟨hz, hzm, hzle⟩, hzmin⟩ := exists_least _ hL
        have hz1 : 1 ≤ z := by
          rcases Nat.eq_zero_or_pos z with h | h
          · have h2 := hz.2.2
            rw [h, add_zero] at h2
            exact absurd heA h2
          · exact h
        have htr := transfer A B e n m (z - 1) (by omega) (by
          intro b hbB hbn hbA hbt
          by_contra hnot
          exact hzmin b (by omega) ⟨⟨hbB, hbn, hbA⟩, by omega, by omega⟩)
        have hzA : z ∈ A := by
          have h1 := hbelow 0 h0A (by omega) z hz.1 (by omega)
          rwa [zero_add] at h1
        have h3 := cnt_three A z (m - z) hz1 hzA (fun a ha _ har => by
          have h1 := hbelow a ha (by omega) z hz.1 (by omega)
          rwa [add_comm] at h1)
        rw [show z + (m - z) = m by omega] at h3
        have hi : γ * ((z - 1 : ℕ) : ℝ) ≤ (cnt A (z - 1) : ℝ) + (cnt B (z - 1) : ℝ) := by
          rcases Nat.eq_or_lt_of_le hz1 with h1 | h1
          · rw [← h1]
            simp [cnt_zero]
          · exact H (z - 1) (by omega) (by omega)
        have hr : γ * ((m - z : ℕ) : ℝ) ≤ (cnt A (m - z) : ℝ) :=
          key (m - z) (by omega)
            (fun a ha b hb hab => hbelow a ha (by omega) b hb (by omega))
        have hcast : (m : ℝ) = ((z - 1 : ℕ) : ℝ) + 1 + ((m - z : ℕ) : ℝ) := by
          rw [Nat.cast_sub hz1, Nat.cast_sub hzle]
          push_cast
          ring
        have h3R : (cnt A (z - 1) : ℝ) + 1 + (cnt A (m - z) : ℝ) ≤ (cnt A m : ℝ) := by
          exact_mod_cast h3
        have htrR : (cnt A m : ℝ) + (cnt B (z - 1) : ℝ) ≤
            (cnt (A ∪ (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b)) m : ℝ) +
            (cnt (B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A))) m : ℝ) := by
          exact_mod_cast htr
        have hexp : γ * (((z - 1 : ℕ) : ℝ) + 1 + ((m - z : ℕ) : ℝ)) =
            γ * ((z - 1 : ℕ) : ℝ) + γ + γ * ((m - z : ℕ) : ℝ) := by ring
        rw [hcast, hexp]
        linarith
      · have htr := transfer A B e n m m le_rfl (by
          intro b hbB hbn hbA hbt
          by_contra hnot
          exact hL ⟨b, ⟨hbB, hbn, hbA⟩, by omega, hbt⟩)
        have htrR : (cnt A m : ℝ) + (cnt B m : ℝ) ≤
            (cnt (A ∪ (B.filter (fun b => e + b ≤ n ∧ e + b ∉ A)).image (fun b => e + b)) m : ℝ) +
            (cnt (B.filter (fun b => ¬ (e + b ≤ n ∧ e + b ∉ A))) m : ℝ) := by
          exact_mod_cast htr
        have h1 := H m hm1 hmn
        linarith
    exact IHk _ hlt _ _ C rfl h0A' h0B' hH' hC'

lemma card_subtype_eq (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    Nat.card {x : ℕ // 1 ≤ x ∧ x ≤ N ∧ p x} = ((Finset.Icc 1 N).filter p).card := by
  have h1 : {x : ℕ | 1 ≤ x ∧ x ≤ N ∧ p x} = ↑((Finset.Icc 1 N).filter p) := by
    ext x
    simp [and_assoc]
  have h2 : Nat.card {x : ℕ // 1 ≤ x ∧ x ≤ N ∧ p x} =
      Set.ncard {x : ℕ | 1 ≤ x ∧ x ≤ N ∧ p x} := rfl
  rw [h2, h1, Set.ncard_coe_finset]

theorem mann_sets (A B : Set ℕ) (h0A : (0 : ℕ) ∈ A) (h0B : (0 : ℕ) ∈ B) (α β : ℝ)
    (hA : ∀ N : ℕ, 1 ≤ N → α * (N : ℝ) ≤ (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ n ∈ A} : ℝ))
    (hB : ∀ N : ℕ, 1 ≤ N → β * (N : ℝ) ≤ (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ n ∈ B} : ℝ))
    (N : ℕ) :
    min 1 (α + β) * (N : ℝ) ≤
      (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ ∃ a ∈ A, ∃ b ∈ B, a + b = n} : ℝ) := by
  classical
  have hcnt : ∀ (p : ℕ → Prop) (m : ℕ), m ≤ N →
      cnt ((Finset.Icc 0 N).filter p) m = Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ m ∧ p n} := by
    intro p m hm
    rw [card_subtype_eq]
    unfold cnt
    congr 1
    ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · intro h
      exact ⟨h.1, h.2.2⟩
    · intro h
      exact ⟨h.1, ⟨by omega, by omega⟩, h.2⟩
  have hmain := mann_core (min 1 (α + β)) (min_le_left _ _) N _
    ((Finset.Icc 0 N).filter (fun x => x ∈ A)) ((Finset.Icc 0 N).filter (fun x => x ∈ B))
    ((Finset.Icc 0 N).filter (fun n => ∃ a ∈ A, ∃ b ∈ B, a + b = n)) rfl
    (by rw [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, Nat.zero_le _⟩, h0A⟩)
    (by rw [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, Nat.zero_le _⟩, h0B⟩)
    (by
      intro m hm1 hmN
      rw [hcnt (fun x => x ∈ A) m hmN, hcnt (fun x => x ∈ B) m hmN]
      have h1 := hA m hm1
      have h2 := hB m hm1
      have h3 : min 1 (α + β) * (m : ℝ) ≤ (α + β) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)
      linarith)
    (by
      intro a ha b hb hab
      rw [mem_filter] at ha hb
      rw [mem_filter, mem_Icc]
      exact ⟨⟨Nat.zero_le _, hab⟩, a, ha.2, b, hb.2, rfl⟩)
  rw [hcnt (fun n => ∃ a ∈ A, ∃ b ∈ B, a + b = n) N le_rfl] at hmain
  exact hmain

theorem prime_basis
    (hV : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Odd n →
      ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n) :
    ∃ S : ℕ, 2 ≤ S ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ S ∧
          ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
            Finset.sum Finset.univ f = n := by
  obtain ⟨N₀, hV⟩ := hV
  refine ⟨N₀ + 4, by omega, ?_⟩
  intro n hn
  by_cases hbig : N₀ + 3 ≤ n
  · rcases Nat.even_or_odd n with he | ho
    · have hodd : Odd (n - 3) := by
        obtain ⟨j, hj⟩ := he
        exact ⟨j - 2, by omega⟩
      obtain ⟨p, q, r, hp, hq, hr, hs⟩ := hV (n - 3) (by omega) hodd
      refine ⟨4, by omega, by omega, ![p, q, r, 3], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hp
        · exact hq
        · exact hr
        · exact Nat.prime_three
      · rw [Fin.sum_univ_four]
        show p + q + r + 3 = n
        omega
    · obtain ⟨p, q, r, hp, hq, hr, hs⟩ := hV n (by omega) ho
      refine ⟨3, by omega, by omega, ![p, q, r], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hp
        · exact hq
        · exact hr
      · rw [Fin.sum_univ_three]
        exact hs
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨j, hj⟩ := he
      refine ⟨j, by omega, by omega, fun _ => 2, fun _ => Nat.prime_two, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · obtain ⟨j, hj⟩ := ho
      refine ⟨j, by omega, by omega, fun i => if (i : ℕ) = 0 then 3 else 2, ?_, ?_⟩
      · intro i
        show Nat.Prime (if (i : ℕ) = 0 then 3 else 2)
        split_ifs
        · exact Nat.prime_three
        · exact Nat.prime_two
      · rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 3 else 2) j]
        have h1 : ∀ i ∈ Finset.range j, (if i = 0 then 3 else 2) = 2 + (if i = 0 then 1 else 0) := by
          intro i _
          split_ifs <;> rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, Finset.sum_ite_eq']
        have h2 : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        simp only [h2, ite_true]
        omega

end Conjectures.Goldbach.Mann1942SchnirelmannDensityAndPrimeBasisAux

theorem Conjectures.Goldbach.Mann1942SchnirelmannDensityAndPrimeBasis : (letI := Classical.propDecidable;
    (∀ A B : Set ℕ, (0 : ℕ) ∈ A → (0 : ℕ) ∈ B →
      ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
        (∀ N : ℕ, 1 ≤ N → α * (N : ℝ) ≤ (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ n ∈ A} : ℝ)) →
        (∀ N : ℕ, 1 ≤ N → β * (N : ℝ) ≤ (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ n ∈ B} : ℝ)) →
        ∀ N : ℕ, 1 ≤ N →
          min 1 (α + β) * (N : ℝ) ≤
            (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ ∃ a ∈ A, ∃ b ∈ B, a + b = n} : ℝ)) ∧
    (∃ S : ℕ, 2 ≤ S ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ S ∧
          ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
            Finset.sum Finset.univ f = n)) := by
  refine ⟨?_, ?_⟩
  · intro A B h0A h0B α β _ _ hA hB N _
    exact Conjectures.Goldbach.Mann1942SchnirelmannDensityAndPrimeBasisAux.mann_sets
      A B h0A h0B α β hA hB N
  · exact Conjectures.Goldbach.Mann1942SchnirelmannDensityAndPrimeBasisAux.prime_basis
      Conjectures.Goldbach.VinogradovThreePrimes
