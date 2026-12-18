import Conjectures.TriangleLogSaving.Lc3.Tag

namespace LC3
open Finset

def lab (M B : ℕ) (a : (Fin (M/B) → Bool) → Bool) (n : ℕ) : ℂ :=
  if n ∈ Finset.Icc ((4*2^M)/2) (4*2^M) then
    (if a (tag M B ((n-((4*2^M)/2))/2)) then 1 else 0) else 0

namespace MicroAux

def edge (N L D : ℕ) : Finset ℕ :=
  (range (N/L + 1)).biUnion fun j => Icc (j*L - D) (j*L + D)

lemma edge_card (N L D : ℕ) (hD : 1 ≤ D) :
    (edge N L D).card ≤ 100 * (N/L + 1) * D := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ range (N/L+1), 100 * D := by
      refine sum_le_sum (fun j _ => ?_)
      rw [Nat.card_Icc]
      omega
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring

lemma edge_sep {N L D n m c : ℕ} (hn : n ∉ edge N L D)
    (hd : Nat.dist n m ≤ D) (hc : c ≤ N) (hcl : L ∣ c) :
    (n < c ∧ m < c) ∨ (c < n ∧ c < m) := by
  have ho : n ∉ Icc (c-D) (c+D) := by
    intro h
    apply hn
    refine mem_biUnion.mpr ⟨c/L, mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right hc)),?_⟩
    rwa [Nat.div_mul_cancel hcl]
  rw [mem_Icc] at ho
  unfold Nat.dist at hd
  omega

def ix (H n : ℕ) := (n - 2*H)/2

lemma ix_mod (H n b : ℕ) (hn : 2*H ≤ n) (hb : b ∣ H) :
    ix H n % b = (n/2) % b := by
  have he : n/2 = ix H n + H := by unfold ix; omega
  rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hb, Nat.add_zero, Nat.mod_mod]

lemma ix_le (H L n m : ℕ) (hL : 0 < L) (hd : L ∣ H)
    (hn : n < 4*H) (hlo : 2*H ≤ n)
    (hsel : ∀ c, c ≤ 4*H → L ∣ c → c ≤ n → c ≤ m) :
    ix H n / L ≤ ix H m / L := by
  let a := ix H n / L
  have ha : a*L ≤ ix H n := Nat.div_mul_le_self _ _
  have hn' : 2 * H + 2 * (a*L) ≤ n := by unfold ix at ha; omega
  have hd' : L ∣ 2*H+2*(a*L) :=
    dvd_add (dvd_mul_of_dvd_right hd 2) (dvd_mul_of_dvd_right (dvd_mul_left L a) 2)
  have hm' := hsel _ (hn'.trans hn.le) hd' hn'
  refine (Nat.le_div_iff_mul_le hL).mpr ?_
  change a * L ≤ ix H m
  unfold ix
  omega

lemma same_tag {M B r D n m : ℕ} {S : Finset ℕ} (hB : B ≤ M) (hr : r ≤ M)
    (hs : ∀ x y : ℕ, x < 2^M → y < 2^M → x % 2^B ∉ S → x / 2^r = y / 2^r →
      tag M B x = tag M B y)
    (hn : n ∉ edge (4*2^M) (2^r) D) (hd : Nat.dist n m ≤ D)
    (hg : (n/2) % 2^B ∉ S) (hlo : 2*2^M < n) (hhi : n < 4*2^M)
    (hle : 2*2^M < m) (hlt : m < 4*2^M) :
    tag M B (ix (2^M) n) = tag M B (ix (2^M) m) := by
  have hL : (0:ℕ) < 2^r := by positivity
  have hdiv : 2^r ∣ (2:ℕ)^M := Nat.pow_dvd_pow 2 hr
  apply hs
  · unfold ix; omega
  · unfold ix; omega
  · rwa [ix_mod _ _ _ hlo.le (Nat.pow_dvd_pow 2 hB)]
  · apply le_antisymm
    · refine ix_le _ _ _ _ hL hdiv hhi hlo.le ?_
      intro c hc hc' hcn
      have := edge_sep hn hd hc hc'
      omega
    · refine ix_le _ _ _ _ hL hdiv hlt hle.le ?_
      intro c hc hc' hcm
      have := edge_sep hn hd hc hc'
      omega

lemma stable {M B r D n m : ℕ} {S : Finset ℕ} (hB : B ≤ M) (hr : r ≤ M)
    (hs : ∀ x y : ℕ, x < 2^M → y < 2^M → x % 2^B ∉ S → x / 2^r = y / 2^r →
      tag M B x = tag M B y)
    (hn : n ∉ edge (4*2^M) (2^r) D) (hd : Nat.dist n m ≤ D)
    (hg : (n/2) % 2^B ∉ S) (a : (Fin (M/B) → Bool) → Bool) :
    lab M B a n = lab M B a m := by
  have hdiv : 2^r ∣ (2:ℕ)^M := Nat.pow_dvd_pow 2 hr
  have hl := edge_sep hn hd (show 2*2^M ≤ 4*2^M by omega) (dvd_mul_of_dvd_right hdiv 2)
  have hu := edge_sep hn hd (le_refl (4*2^M)) (dvd_mul_of_dvd_right hdiv 4)
  have he : (4*2^M)/2 = 2*2^M := by omega
  simp only [lab,he,mem_Icc]
  rcases hl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp only [not_le.mpr h₁,not_le.mpr h₂,false_and,ite_false]
  rcases hu with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · have ht := same_tag hB hr hs hn hd hg h₁ h₃ h₂ h₄
    unfold ix at ht
    simp only [h₁.le,h₂.le,h₃.le,h₄.le,ht,true_and,ite_true]
  · simp only [not_le.mpr h₃,not_le.mpr h₄,and_false,ite_false]

end MicroAux

theorem micro (M B r D : ℕ) (hM : B ≤ M) (hB : 1 ≤ B) (hr : 2*r ≤ B) (hD : 1 ≤ D) :
    let N := 4*2^M
    ∃ S U : Finset ℕ, S ⊆ Finset.range (2^B) ∧
      (S.card:ℝ) ≤ 100*(r+1)*(2:ℝ)^B / Real.sqrt B ∧ U.card ≤ 100 * (N/2^r + 1) * D ∧
      ∀ n : ℕ, n ∉ U → (n/2) % (2^B) ∉ S → ∀ m : ℕ, Nat.dist n m ≤ D →
        ∀ a : (Fin (M/B) → Bool) → Bool, lab M B a n = lab M B a m := by
  obtain ⟨S,hsub,hcard,hs⟩ := tag_good M B r hM hB hr
  refine ⟨S, MicroAux.edge (4*2^M) (2^r) D, hsub,hcard,MicroAux.edge_card _ _ _ hD,?_⟩
  intro n hn hg m hd a
  exact MicroAux.stable hM (by omega : r ≤ M) hs hn hd hg a

end LC3
