import Conjectures.TriangleLogSaving.SM24.Grid

noncomputable section
namespace Mesh24
open Finset

private lemma pick_shift {A : Finset ℂ} {m : ℕ} {q r s : ℝ} (hq : 0 < q) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ ((m:ℝ)+1)*A.card*(5/q^21) ∧
      ∀ i ≤ m, ∀ z ∈ A, 2/q^21 < |z.re-edge (s+u) r i| := by
  classical
  let B := (range (m+1)) ×ˢ A
  let d : ℝ := 5/q^21
  let bad (n : ℕ) (p : ℕ × ℂ) := |p.2.re-edge (s+n*d) r p.1| ≤ 2/q^21
  have hbad {i j : ℕ} (hij : i < j) {p : ℕ × ℂ} (h : bad i p) (g : bad j p) : False := by
    have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h'' : ((i:ℝ)+1)*d ≤ j*d := by gcongr
    have h₂ := (abs_le.mp g).1
    have h₃ := (abs_le.mp h).2
    have h₄ : 2/q^21 + 2/q^21 < d := by
      rw [←add_div]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    unfold edge at h₂ h₃
    linarith only [h'',h₂,h₃,h₄]
  have hex : ∃ n ∈ range (B.card+1), ∀ p ∈ B, ¬bad n p := by
    by_contra! hn
    choose! f hf hb using hn
    have hc : B.card < (range (B.card+1)).card := by simp
    obtain ⟨i,hi,j,hj,hne,he⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (fun n hn => hf n hn)
    have h := hb i hi
    rw [he] at h
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact hbad hij h (hb j hj)
    · exact hbad hji (hb j hj) h
  obtain ⟨n,hn,h⟩ := hex
  have hn' : n ≤ B.card := Nat.le_of_lt_succ (mem_range.mp hn)
  refine ⟨n*d, mul_nonneg (by positivity) (by unfold d; positivity), ?_, ?_⟩
  · have hm : (n:ℝ) ≤ ((m:ℝ)+1)*A.card := by
      simp only [B,card_product,card_range] at hn'
      exact_mod_cast hn'
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  · intro i hi z hz
    exact lt_of_not_ge (h (i,z) (mem_product.mpr ⟨mem_range.mpr (by omega),hz⟩))

set_option maxHeartbeats 800000 in
lemma mesh_translate {q c a : ℝ} {Z : ℂ → ℂ}
    (hq : 3000000000 ≤ q) (ha : 4 ≤ a) (ha' : a ≤ 6) (h : Counted q c Z) :
    ∃ s r : ℝ, 1/1000000 ≤ r ∧ r ≤ 1/10000 ∧
      c - (a+1/q^4) ≤ s ∧ s ≤ c-a ∧ c+a ≤ edge s r 100000 ∧
      edge s r 100000 ≤ c + (a+1/q^4) ∧ ∀ i ≤ 100000, Clear q Z (edge s r i) := by
  classical
  obtain ⟨A,hz,hc,-⟩ := h
  have h₀ : 0 < q := by linarith
  have h₁ : 1 ≤ q := by linarith
  have h₄ : 1/q^4 ≤ 1/4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (le_trans (show (4:ℝ) ≤ 2^4 by norm_num) (by gcongr; linarith))
  let b := 1/q^4
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1/4 := h₄
  let r := (a+b/2)/100000
  have hr : 1/1000000 ≤ r := by unfold r; linarith
  have hr' : r ≤ 1/10000 := by unfold r; linarith
  obtain ⟨u,hu,hup,hu'⟩ := pick_shift (m:=100000) (A:=A) (r:=r) (s:=c-(a+b/2)) h₀
  have ht : u ≤ b/2 := by
    apply hup.trans
    have h' : ((100000:ℕ):ℝ) + 1 = (100001:ℝ) := by norm_num
    rw [h']
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 100001 by norm_num))
      (show 0 ≤ 5/q^21 by positivity))
    unfold b
    calc
      _ = 500005000 / (q*q^4) := by field_simp; ring
      _ ≤ 1/q^4/2 := by field_simp; linarith
  let s := c - (a+b/2) + u
  have hend : edge s r 100000 = c + (a+b/2) + u := by
    unfold edge s r
    push_cast
    ring
  have hs : c-(a+b) ≤ s := by unfold s; linarith
  have hupp : edge s r 100000 ≤ c+(a+b) := by rw [hend]; linarith
  refine ⟨s,r,hr,hr',hs,?_,?_,hupp,?_⟩
  · unfold s; linarith
  · rw [hend]; linarith
  · intro i hi y hy hzy
    have hrl : 0 < r := by linarith
    have h₅ := edge_le s r hrl hi
    have h₆ := edge_le s r hrl (Nat.zero_le i)
    rw [edge_zero] at h₆
    have h₇ : 2/q^21 ≤ 1/4 :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (show (8:ℝ) ≤ q^21 from (show (8:ℝ) ≤ 2^21 by norm_num).trans (by gcongr; linarith)))
        (by norm_num)
    have hym : (y:ℂ) ∈ A := by
      refine hz _ ?_ (by simp) hzy
      rw [Complex.ofReal_re,abs_le]
      obtain ⟨hyl,hyu⟩ := abs_le.mp hy
      constructor <;> linarith
    exact (not_lt_of_ge hy) (hu' i hi y hym)

end Mesh24
