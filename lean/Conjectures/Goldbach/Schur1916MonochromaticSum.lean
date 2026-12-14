import Mathlib

namespace GoldbachSchur

open Finset

private def bound (r : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 => r * bound r k + 1

private theorem bound_two {r : ℕ} (h : 1 ≤ r) (k : ℕ) : 2 ≤ bound r k := by
  induction k with
  | zero => simp [bound]
  | succ k ih =>
    rw [bound]
    have hh : bound r k ≤ r * bound r k :=
      calc bound r k = 1 * bound r k := (one_mul _).symm
           _ ≤ r * bound r k := Nat.mul_le_mul_right _ h
    omega

private theorem triangle {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) (k : ℕ)
    (p : Finset (Fin r)) (hp : p.card = k) (s : Finset ℕ) (hs : bound r k ≤ s.card)
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → c (b-a) ∈ p) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ d ∈ s, a < b ∧ b < d ∧
      c (b-a) = c (d-b) ∧ c (d-b) = c (d-a) := by
  classical
  induction k generalizing p s with
  | zero =>
    change 2 ≤ s.card at hs
    have ha : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' ha
    have ham : a ∈ s := min'_mem s ha
    obtain ⟨b, hbm, hab⟩ := exists_mem_ne (by omega : 1 < s.card) a
    have hlt : a < b := lt_of_le_of_ne (min'_le s b hbm) hab.symm
    have hemp : p = ∅ := card_eq_zero.mp hp
    simpa [hemp] using (h a ham b hbm hlt)
  | succ k ih =>
    have ha : s.Nonempty := card_pos.mp (by have hh := bound_two hr (k+1); omega)
    let a := s.min' ha
    have ham : a ∈ s := min'_mem s ha
    have hl (b : ℕ) (hb : b ∈ s.erase a) : a < b :=
      lt_of_le_of_ne (min'_le s b (mem_of_mem_erase hb)) (ne_of_mem_erase hb).symm
    let T (v : Fin r) := (s.erase a).filter (fun b => c (b-a) = v)
    have hMap (b : ℕ) (hb : b ∈ s.erase a) : c (b-a) ∈ p :=
      h a ham b (mem_of_mem_erase hb) (hl b hb)
    have hCard : (s.erase a).card = ∑ v ∈ p, (T v).card :=
      card_eq_sum_card_fiberwise hMap
    have hh : r * bound r k ≤ (s.erase a).card := by
      have hS : r * bound r k + 1 ≤ s.card := hs
      have hE := card_erase_add_one ham
      omega
    have hChoose : ∃ v ∈ p, bound r k ≤ (T v).card := by
      by_contra! hn
      have hb : 0 < bound r k := by have hh := bound_two hr k; omega
      have hpmax : p.card ≤ r := by simpa using (card_le_univ p)
      have hu : (∑ v ∈ p, (T v).card) ≤ p.card * (bound r k - 1) := calc
        _ ≤ ∑ _v ∈ p, (bound r k - 1) := sum_le_sum fun v hv => by have hv' := hn v hv; omega
        _ = _ := by simp
      have h' := hu.trans (Nat.mul_le_mul_right (bound r k - 1) hpmax)
      have ht := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hb (by omega : 0 < 1))
        (show 0 < r by omega)
      exact (not_lt_of_ge hh) (hCard ▸ h'.trans_lt ht)
    obtain ⟨v, hv, hT⟩ := hChoose
    have hm (b : ℕ) (hb : b ∈ T v) : b ∈ s.erase a :=
      (mem_filter.mp hb).1
    have hc (b : ℕ) (hb : b ∈ T v) : c (b-a) = v :=
      (mem_filter.mp hb).2
    by_cases hTri : ∃ b ∈ T v, ∃ d ∈ T v, b < d ∧ c (d-b) = v
    · obtain ⟨b, hb, d, hd, hbd, hcol⟩ := hTri
      exact ⟨a, ham, b, mem_of_mem_erase (hm b hb), d, mem_of_mem_erase (hm d hd),
        hl b (hm b hb), hbd, (hc b hb).trans hcol.symm, hcol.trans (hc d hd).symm⟩
    · have hP : (p.erase v).card = k := by rw [card_erase_of_mem hv, hp]; omega
      have hAllowed (b : ℕ) (hb : b ∈ T v) (d : ℕ) (hd : d ∈ T v) (hbd : b < d) :
          c (d-b) ∈ p.erase v :=
        mem_erase.mpr ⟨(fun he => hTri ⟨b,hb,d,hd,hbd,he⟩),
          h b (mem_of_mem_erase (hm b hb)) d (mem_of_mem_erase (hm d hd)) hbd⟩
      obtain ⟨b,hb,d,hd,e,he,hbd,hde,h₁,h₂⟩ := ih (p.erase v) hP (T v) hT hAllowed
      exact ⟨b,mem_of_mem_erase (hm b hb),d,mem_of_mem_erase (hm d hd),e,
        mem_of_mem_erase (hm e he),hbd,hde,h₁,h₂⟩

end GoldbachSchur

theorem Conjectures.Goldbach.Schur1916MonochromaticSum : (letI := Classical.propDecidable;
∀ r : ℕ, r ≥ 1 → ∃ S : ℕ, S ≥ 1 ∧ ∀ c : ℕ → Fin r,
  ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ S ∧ 1 ≤ y ∧ y ≤ S ∧ 1 ≤ z ∧ z ≤ S ∧
    x + y = z ∧ c x = c y ∧ c y = c z) := by
  classical
  intro r hr
  let S := GoldbachSchur.bound r r
  refine ⟨S, (by have h := GoldbachSchur.bound_two hr r; omega), ?_⟩
  intro c
  obtain ⟨a,ha,b,hb,d,hd,hab,hbd,h₁,h₂⟩ :=
    GoldbachSchur.triangle hr c r Finset.univ (by simp) (Finset.range S)
      (by simp [S]) (by simp)
  simp only [Finset.mem_range] at ha hb hd
  exact ⟨b-a, d-b, d-a, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, h₁, h₂⟩
