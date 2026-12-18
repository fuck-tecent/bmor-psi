import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.ArxivProblems.CrossingPower.FpAlgebra

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Patch Diagonal.Crossing
namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime] {w s d : ℕ}

theorem fp_spanned_of_small_family {τ : Bdy w s → ZMod p} {l}
    {I : Type} [Fintype I] (a : I → Bdy w s) (hI : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ZMod p,
      ∀ z, τ (splice l x z) = ∑ i, τ (splice l (a i) z) * c i) :
    FpSpanned τ d l := by
  classical
  obtain ⟨f⟩ : Nonempty (I ↪ Label d) := Function.Embedding.nonempty_of_card_le (by
    simpa [Label] using hI)
  refine ⟨Function.extend f a (fun _ => default), fun x => ?_⟩
  obtain ⟨c, ec⟩ := h x
  refine ⟨Function.extend f c 0, fun z => ?_⟩
  rw [ec]
  refine Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [Function.extend_apply' c _ _ hj]
    simp
  · rw [f.injective.extend_apply, f.injective.extend_apply]

theorem fp_spanned_of_decomp {τ : Bdy w s → ZMod p}
    {l : List (Fin s)} {T : Type} [Fintype T] (piece : T → Bdy w s → ZMod p)
    (sum : ∀ x, τ x = ∑ t, piece t x)
    (rect : ∀ t x y, piece t (splice l x y) * piece t (splice l y x) =
      piece t x * piece t y) (hT : Fintype.card T ≤ 2^d) : FpSpanned τ d l := by
  classical
  let pivot (t) := if h : ∃ x, piece t x ≠ 0 then h.choose else default
  let φ x t := piece t (splice l x (pivot t))
  obtain ⟨r, rep, hr, h⟩ := finite_field_family_proved φ
  refine fp_spanned_of_small_family rep (by simpa using hr.trans hT) fun x => ?_
  obtain ⟨c, eq⟩ := h x
  refine ⟨c, fun z => ?_⟩
  simp only [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz : ∃ a, piece t a ≠ 0
  · have hp : piece t (pivot t) ≠ 0 := by
      simpa only [pivot, dite_eq_left hz] using hz.choose_spec
    have factor (y) : piece t (splice l y z) * piece t (pivot t) =
        φ y t * piece t (splice l (pivot t) z) := by
      rw [← rect]
      unfold φ
      congr 2 <;> funext <;> simp +contextual [splice]
    apply mul_right_cancel₀ hp
    rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_right_comm _ (c i) _, ← factor, mul_right_comm]
  · push Not at hz
    simp [hz]

theorem FpThin.leaf {τ : Bdy w s → ZMod p} (k : Fin s)
    (h : FpSpanned τ d [k]) : FpThin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g he using fun a => h (fun _ => a)
  refine ⟨rep, _, FpDecoder.leaf k g, fun x z => ?_⟩
  rw [show splice [k] x z = splice [k] (fun _ => x k) z by
    funext i
    by_cases hi : i = k <;> simp [splice,hi]]
  exact he _ _

theorem FpThin.fork {τ : Bdy w s → ZMod p} {l r}
    (hL : FpThin τ d l) (hR : FpThin τ d r)
    (hd : l.Disjoint r) (h : FpSpanned τ d (l ++ r)) : FpThin τ d (l ++ r) := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g eg using fun i j => h (splice l (a i) (b j))
  refine ⟨rep, _, FpDecoder.fork hd dL dR g, fun x z => ?_⟩
  have e : splice (l ++ r) x z = splice l x (splice r x z) := by
    rw [splice_append, show splice l x x = x by funext; simp [splice]]
  simp only [Finset.mul_sum]
  rw [e, eL]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [splice_comm hd, eR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← splice_comm hd, splice_append, eg]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem fp_thin_noncrossing {τ : Bdy w s → ZMod p} {d N : ℕ} {chord : ℕ → ℕ → Prop}
    (hplan : Noncrossing chord) (hs : 0 < s) (hsN : s ≤ N)
    (hc : ∀ i j, chord i j → j < N)
    (hspan : ∀ a b, Allowed chord a b → FpSpanned τ d (interval s a b)) :
    FpThin τ d (List.ofFn id) := by
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      FpThin τ d (interval s a b) by
    have hall : Allowed chord 0 N := fun i j hij => by have := hc i j hij; omega
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    rw [← he]
    exact this N 0 N hs (by omega) (by omega) hall
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hab hlen h
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := h.split hplan hspl
      have h₁ := ih a m ha ham (by omega) hL
      rw [interval_append ham.le hmb.le]
      by_cases hm : m < s
      · refine h₁.fork (ih m b hm hmb (by omega) hR) ?_ ?_
        · intro i h₁ h₂
          rw [mem_interval] at h₁ h₂
          omega
        · rw [← interval_append ham.le hmb.le]
          exact hspan a b h
      · have : interval s m b = [] := by
          apply List.length_eq_zero_iff.mp
          rw [interval, List.length_drop, List.length_take, List.length_ofFn]
          omega
        rwa [this, List.append_nil]
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn]
        omega
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp hone
      rw [hk]
      apply FpThin.leaf
      rw [← hk]
      exact hspan a b h


end CharPTensorPrice

