import Conjectures.Goldbach.LinnikFourUnconditional.A1
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4SeriesAuxBasic.lean; lean/Goldbach/Linnik4SeriesAuxLaws.lean; lean/Goldbach/Linnik4SeriesAuxPack.lean; lean/Goldbach/Linnik4SeriesCheck01.lean; lean/Goldbach/Linnik4SeriesCheck02.lean
Modified by cjz97: module regrouping and supported command scopes; local compatibility spellings
-/


section
namespace Goldbach.Lk4T
open Finset
def posN (d k j : ℕ) : ℕ :=
  if k = 0 then 4 ^ (j + 1) % d else if k = 1 then 2 * 4 ^ j % d else
  if k = 2 then (d - 4 ^ (j + 1) % d) % d else (d - 2 * 4 ^ j % d) % d
def cntG (L : ℕ → ℕ) (d : ℕ) : List ℕ → ZMod d → ℕ
  | [], c => if c = 0 then 1 else 0
  | k :: ks, c => ∑ j ∈ range (L k), cntG L d ks (c - (posN d k j : ZMod d))
def lawZ (d o : ℕ) (ks : List ℕ) (c : ZMod d) : ℕ := cntG (fun _ => o) d ks c
lemma posN_lt {d : ℕ} (hd : 0 < d) (k j : ℕ) : posN d k j < d := by
  unfold posN
  split_ifs <;> exact Nat.mod_lt _ hd
lemma cntG_le (L : ℕ → ℕ) (d : ℕ) : ∀ (ks : List ℕ) (c : ZMod d),
    cntG L d ks c ≤ (ks.map L).prod
  | [], c => by
    simp only [cntG, List.map_nil, List.prod_nil]
    split_ifs <;> omega
  | k :: ks, c => by
    simp only [cntG, List.map_cons, List.prod_cons]
    calc ∑ j ∈ range (L k), cntG L d ks (c - (posN d k j : ZMod d))
        ≤ ∑ _j ∈ range (L k), (ks.map L).prod := sum_le_sum fun j _ => cntG_le L d ks _
      _ = L k * (ks.map L).prod := by rw [sum_const, card_range, smul_eq_mul]
lemma lawZ_le (d o : ℕ) (ks : List ℕ) (c : ZMod d) : lawZ d o ks c ≤ o ^ ks.length := by
  have h := cntG_le (fun _ => o) d ks c
  simpa [lawZ, List.map_const', List.prod_replicate] using h
end Goldbach.Lk4T
end

section
namespace Goldbach.Lk4T
open Finset Goldbach.Linnik Goldbach.Linnik4
noncomputable section
def lenK (l k : ℕ) : ℕ := if k % 2 = 0 then l / 2 else (l + 1) / 2
def dZ (k j : ℕ) : ℤ :=
  if k = 0 then -(4 ^ (j + 1)) else if k = 1 then -(2 * 4 ^ j) else
  if k = 2 then 4 ^ (j + 1) else 2 * 4 ^ j
def cl (k : ℕ) : ℤ := if k = 0 then -1 else if k = 1 then -2 else if k = 2 then 1 else 2
def sh : List ℕ → ℤ
  | [] => 0
  | k :: ks => cl k + sh ks
def kinds (m : Mono) : List ℕ :=
  List.replicate m.a 0 ++ List.replicate m.b 1 ++ List.replicate m.c 2 ++ List.replicate m.d 3
lemma kinds_length (m : Mono) : (kinds m).length = m.deg := by
  simp [kinds, Mono.deg]; omega
lemma posN_cast {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (posN d k j : ZMod d) = -((dZ k j : ℤ) : ZMod d) := by
  unfold posN dZ
  split_ifs
  · rw [ZMod.natCast_mod]; push_cast; ring
  · rw [ZMod.natCast_mod]; push_cast; ring
  · rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hd).le, ZMod.natCast_self, ZMod.natCast_mod]
    push_cast; ring
  · rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hd).le, ZMod.natCast_self, ZMod.natCast_mod]
    push_cast; ring
lemma dZ_abs {l k j : ℕ} (hj : j < lenK l k) : |dZ k j| ≤ 2 ^ l := by
  have h4 : ∀ n : ℕ, (4 : ℤ) ^ n = 2 ^ (2 * n) := fun n => by rw [pow_mul]; norm_num
  have hle : ∀ e : ℕ, e ≤ l → (2 : ℤ) ^ e ≤ 2 ^ l := fun e he =>
    pow_le_pow_right₀ (by norm_num) he
  unfold lenK at hj
  unfold dZ
  split_ifs with h0 h1 h2 <;> subst_vars
  · rw [abs_neg, abs_of_pos (by positivity), h4]; exact hle _ (by simp at hj; omega)
  · rw [abs_neg, abs_of_pos (by positivity), h4, ← pow_succ']
    exact hle _ (by simp at hj; omega)
  · rw [abs_of_pos (by positivity), h4]; exact hle _ (by simp at hj; omega)
  · rw [abs_of_pos (by positivity), h4, ← pow_succ']
    exact hle _ (by split_ifs at hj <;> omega)
lemma dZ_mod3 (k j : ℕ) : dZ k j % 3 = cl k % 3 := by
  have h4 : ∀ n : ℕ, (4 : ℤ) ^ n ≡ 1 [ZMOD 3] := fun n => by
    simpa using (show (4 : ℤ) ≡ 1 [ZMOD 3] by decide).pow n
  unfold dZ cl
  split_ifs
  · exact (h4 (j + 1)).neg
  · exact ((h4 j).mul_left 2).neg
  · exact h4 (j + 1)
  · exact (h4 j).mul_left 2
lemma dZ_cast_period {d o : ℕ} (h4 : (4 : ZMod d) ^ o = 1) (k j : ℕ) :
    ((dZ k (j + o) : ℤ) : ZMod d) = ((dZ k j : ℤ) : ZMod d) := by
  unfold dZ
  split_ifs <;> push_cast <;>
    simp only [show j + o + 1 = (j + 1) + o by ring, pow_add, h4, mul_one]
lemma posN_period {d o : ℕ} (hd : 0 < d) (h4 : (4 : ZMod d) ^ o = 1) (k j : ℕ) :
    (posN d k (j + o) : ZMod d) = posN d k j := by
  rw [posN_cast hd, posN_cast hd, dZ_cast_period h4]
def TS (L : ℕ → ℕ) : List ℕ → (ℤ → ℝ) → ℤ → ℝ
  | [], g, x => g x
  | k :: ks, g, x => ∑ j ∈ range (L k), TS L ks g (x + dZ k j)
lemma TS_append (L : ℕ → ℕ) (ks₂ : List ℕ) (g : ℤ → ℝ) :
    ∀ (ks₁ : List ℕ) (x : ℤ), TS L (ks₁ ++ ks₂) g x = TS L ks₁ (TS L ks₂ g) x
  | [], x => rfl
  | k :: ks₁, x => by
    simp only [List.cons_append, TS]
    exact sum_congr rfl fun j _ => TS_append L ks₂ g ks₁ _
lemma TS_add (L : ℕ → ℕ) (g₁ g₂ : ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun y => g₁ y + g₂ y) x = TS L ks g₁ x + TS L ks g₂ x
  | [], x => rfl
  | k :: ks, x => by
    simp only [TS]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => TS_add L g₁ g₂ ks _
lemma TS_smul (L : ℕ → ℕ) (c : ℝ) (g : ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun y => c * g y) x = c * TS L ks g x
  | [], x => rfl
  | k :: ks, x => by
    simp only [TS]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => TS_smul L c g ks _
lemma TS_sum {ι : Type*} (L : ℕ → ℕ) (s : Finset ι) (G : ι → ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun y => ∑ i ∈ s, G i y) x = ∑ i ∈ s, TS L ks (G i) x
  | [], x => rfl
  | k :: ks, x => by
    simp only [TS]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => TS_sum L s G ks _
lemma TS_const (L : ℕ → ℕ) (c : ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun _ => c) x = c * ((ks.map L).prod : ℕ)
  | [], x => by simp [TS]
  | k :: ks, x => by
    simp only [TS, List.map_cons, List.prod_cons]
    rw [sum_congr rfl fun j _ => TS_const L c ks _, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
lemma TS_mono (L : ℕ → ℕ) {D : ℤ} (hδ : ∀ k j, j < L k → |dZ k j| ≤ D) :
    ∀ (ks : List ℕ) (g₁ g₂ : ℤ → ℝ) (x : ℤ),
      (∀ y, |y - x| ≤ ks.length * D → g₁ y ≤ g₂ y) → TS L ks g₁ x ≤ TS L ks g₂ x
  | [], g₁, g₂, x, h => h x (by simp)
  | k :: ks, g₁, g₂, x, h => by
    simp only [TS]
    refine sum_le_sum fun j hj => TS_mono L hδ ks g₁ g₂ _ fun y hy => h y ?_
    have h1 := hδ k j (mem_range.mp hj)
    have h2 : |y - x| ≤ |y - (x + dZ k j)| + |dZ k j| := by
      calc |y - x| = |(y - (x + dZ k j)) + dZ k j| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    simp only [List.length_cons]
    push_cast
    linarith
lemma TS_congr (L : ℕ → ℕ) {D : ℤ} (hδ : ∀ k j, j < L k → |dZ k j| ≤ D) (ks : List ℕ)
    (g₁ g₂ : ℤ → ℝ) (x : ℤ) (h : ∀ y, |y - x| ≤ ks.length * D → g₁ y = g₂ y) :
    TS L ks g₁ x = TS L ks g₂ x :=
  le_antisymm (TS_mono L hδ ks g₁ g₂ x fun y hy => (h y hy).le)
    (TS_mono L hδ ks g₂ g₁ x fun y hy => (h y hy).ge)
lemma TS_mod3 (L : ℕ → ℕ) (φ : ℤ → ℝ) (g : ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ),
      TS L ks (fun y => φ (y % 3) * g y) x = φ ((x + sh ks) % 3) * TS L ks g x
  | [], x => by simp [TS, sh]
  | k :: ks, x => by
    simp only [TS, sh]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [TS_mod3 L φ g ks]
    congr 2
    have := dZ_mod3 k j
    omega
lemma TS_ind {d : ℕ} (hd : 0 < d) (L : ℕ → ℕ) :
    ∀ (ks : List ℕ) (x : ℤ),
      TS L ks (fun y => if ((y : ZMod d) = 0) then 1 else 0) x = (cntG L d ks (x : ZMod d) : ℝ)
  | [], x => by simp only [TS, cntG]; split_ifs <;> simp
  | k :: ks, x => by
    simp only [TS, cntG]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [TS_ind hd L ks]
    congr 2
    rw [posN_cast hd]
    push_cast
    ring
lemma powS_cons {n : ℕ} {s : Finset ℕ} (a : s) (t : Fin n → s) :
    powS (Fin.cons a t : Fin (n + 1) → s) = 2 ^ (a : ℕ) + powS t := by
  simp [powS, Fin.sum_univ_succ]
lemma sum_fin_cons {s : Finset ℕ} (n : ℕ) (H : (Fin (n + 1) → s) → ℝ) :
    ∑ t : Fin (n + 1) → s, H t = ∑ a : s, ∑ t : Fin n → s, H (Fin.cons a t) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => s)
    (fun p => H (Fin.cons p.1 p.2)) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
lemma evens_sum (l : ℕ) (G : ℕ → ℝ) :
    ∑ ν ∈ evens l, G ν = ∑ j ∈ range (l / 2), G (2 * (j + 1)) := by
  symm
  refine sum_nbij' (fun j => 2 * (j + 1)) (fun ν => ν / 2 - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [evens, mem_filter, mem_Icc, Nat.even_iff]; omega
  · intro ν hν
    simp only [evens, mem_filter, mem_Icc, Nat.even_iff] at hν
    simp only [mem_range]; omega
  · intro j _; omega
  · intro ν hν
    simp only [evens, mem_filter, mem_Icc, Nat.even_iff] at hν
    omega
  · intro j _; rfl
lemma odds_sum (l : ℕ) (G : ℕ → ℝ) :
    ∑ ν ∈ odds l, G ν = ∑ j ∈ range ((l + 1) / 2), G (2 * j + 1) := by
  symm
  refine sum_nbij' (fun j => 2 * j + 1) (fun ν => ν / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff]; omega
  · intro ν hν
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff] at hν
    simp only [mem_range]; omega
  · intro j _; omega
  · intro ν hν
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff] at hν
    omega
  · intro j _; rfl
lemma TS_rep (L : ℕ → ℕ) (k : ℕ) (s : Finset ℕ) (σ : ℤ)
    (hs : ∀ G : ℤ → ℝ, ∑ ν ∈ s, G (σ * 2 ^ ν) = ∑ j ∈ range (L k), G (dZ k j)) (F : ℤ → ℝ) :
    ∀ (n : ℕ) (x : ℤ), ∑ t : Fin n → s, F (x + σ * (powS t : ℕ)) =
      TS L (List.replicate n k) F x
  | 0, x => by
    have hpow (t : Fin 0 → s) : powS t = 0 := by
      unfold powS
      exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
    simp [TS, hpow]
  | n + 1, x => by
    rw [sum_fin_cons]
    simp only [powS_cons]
    have e : ∀ a : s, ∑ t : Fin n → s, F (x + σ * ((2 ^ (a : ℕ) + powS t : ℕ) : ℤ)) =
        TS L (List.replicate n k) F (x + σ * 2 ^ (a : ℕ)) := by
      intro a
      rw [← TS_rep L k s σ hs F n]
      refine sum_congr rfl fun t _ => ?_
      congr 1; push_cast; ring
    rw [sum_congr rfl fun a _ => e a]
    rw [Finset.sum_coe_sort s (fun ν => TS L (List.replicate n k) F (x + σ * 2 ^ ν)),
      hs (fun y => TS L (List.replicate n k) F (x + y))]
    rfl
lemma hs_even (l : ℕ) (k : ℕ) (hk : k = 0 ∨ k = 2) (σ : ℤ) (hσ : σ = if k = 0 then -1 else 1)
    (G : ℤ → ℝ) :
    ∑ ν ∈ evens l, G (σ * 2 ^ ν) = ∑ j ∈ range (lenK l k), G (dZ k j) := by
  rw [evens_sum]
  have hl : lenK l k = l / 2 := by unfold lenK; rcases hk with rfl | rfl <;> simp
  rw [hl]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have e : (2 : ℤ) ^ (2 * (j + 1)) = 4 ^ (j + 1) := by rw [pow_mul]; norm_num
  rcases hk with rfl | rfl <;> simp [hσ, dZ, e]
lemma hs_odd (l : ℕ) (k : ℕ) (hk : k = 1 ∨ k = 3) (σ : ℤ) (hσ : σ = if k = 1 then -1 else 1)
    (G : ℤ → ℝ) :
    ∑ ν ∈ odds l, G (σ * 2 ^ ν) = ∑ j ∈ range (lenK l k), G (dZ k j) := by
  rw [odds_sum]
  have hl : lenK l k = (l + 1) / 2 := by unfold lenK; rcases hk with rfl | rfl <;> simp
  rw [hl]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have e : (2 : ℤ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
  rcases hk with rfl | rfl <;> simp [hσ, dZ, e]
theorem patCount_eq (N : ℕ) (m : Mono) (v : ℕ → ℝ) :
    patCount N m v = TS (lenK (ell N)) (kinds m) (fun y => v y.toNat) N := by
  set L := lenK (ell N)
  set F : ℤ → ℝ := fun y => v y.toNat
  have e3 : ∀ y : ℤ, ∑ t : Fin m.d → odds (ell N), F (y + 1 * (powS t : ℕ)) =
      TS L (List.replicate m.d 3) F y :=
    TS_rep L 3 _ 1 (hs_odd _ 3 (by simp) 1 (by simp)) F m.d
  have e2 : ∀ y : ℤ, ∑ t : Fin m.c → evens (ell N),
      TS L (List.replicate m.d 3) F (y + 1 * (powS t : ℕ)) =
      TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F) y :=
    TS_rep L 2 _ 1 (hs_even _ 2 (by simp) 1 (by simp)) _ m.c
  have e1 : ∀ y : ℤ, ∑ t : Fin m.b → odds (ell N),
      TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F) (y + (-1) * (powS t : ℕ)) =
      TS L (List.replicate m.b 1) (TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F)) y :=
    TS_rep L 1 _ (-1) (hs_odd _ 1 (by simp) (-1) (by simp)) _ m.b
  have e0 : ∀ y : ℤ, ∑ t : Fin m.a → evens (ell N),
      TS L (List.replicate m.b 1) (TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F))
        (y + (-1) * (powS t : ℕ)) =
      TS L (List.replicate m.a 0) (TS L (List.replicate m.b 1)
        (TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F))) y :=
    TS_rep L 0 _ (-1) (hs_even _ 0 (by simp) (-1) (by simp)) _ m.a
  unfold kinds
  rw [TS_append, TS_append, TS_append, ← e0]
  unfold patCount
  refine sum_congr rfl fun pe _ => ?_
  rw [← e1]
  refine sum_congr rfl fun po _ => ?_
  rw [← e2]
  refine sum_congr rfl fun qe _ => ?_
  rw [← e3]
  refine sum_congr rfl fun qo _ => ?_
  simp only [F]
  congr 1
  omega
def pG (L : ℕ → ℕ) (d : ℕ) (ks : List ℕ) (c : ZMod d) : ℝ :=
  (cntG L d ks c : ℝ) / ((ks.map L).prod : ℕ)
lemma pG_cons {L : ℕ → ℕ} {d k : ℕ} (hk : 0 < L k) (ks : List ℕ) (c : ZMod d) :
    pG L d (k :: ks) c = (1 / (L k : ℝ)) * ∑ j ∈ range (L k), pG L d ks (c - posN d k j) := by
  unfold pG
  simp only [cntG, List.map_cons, List.prod_cons, Nat.cast_sum, Nat.cast_mul]
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm, one_mul]
lemma pG_nonneg (L : ℕ → ℕ) (d : ℕ) (ks : List ℕ) (c : ZMod d) : 0 ≤ pG L d ks c := by
  unfold pG; positivity
lemma pG_le_one {L : ℕ → ℕ} {d : ℕ} {ks : List ℕ} (hL : ∀ k ∈ ks, 0 < L k) (c : ZMod d) :
    pG L d ks c ≤ 1 := by
  unfold pG
  have hp : 0 < (ks.map L).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hL k hk
  rw [div_le_one (by exact_mod_cast hp)]
  exact_mod_cast cntG_le L d ks c
theorem pG_hybrid {d o Lm : ℕ} (L : ℕ → ℕ) (ho : 0 < o) (hLm : 0 < Lm)
    (hper : ∀ k j, (posN d k (j + o) : ZMod d) = posN d k j) :
    ∀ (ks : List ℕ) (c : ZMod d), (∀ k ∈ ks, Lm ≤ L k) →
      |pG L d ks c - pG (fun _ => o) d ks c| ≤ ks.length * o / Lm
  | [], c, _ => by simp [pG, cntG]
  | k :: ks, c, hL => by
    have hLk : 0 < L k := lt_of_lt_of_le hLm (hL k List.mem_cons_self)
    have hLks : ∀ k' ∈ ks, Lm ≤ L k' := fun k' hk' => hL k' (List.mem_cons_of_mem _ hk')
    rw [pG_cons hLk, pG_cons (L := fun _ => o) ho]
    set g : ℕ → ℝ := fun a => pG (fun _ => o) d ks (c - posN d k a) with hg
    have hgper : ∀ a, g (a + o) = g a := fun a => by simp only [hg, hper]
    have hlR : (0 : ℝ) < L k := by exact_mod_cast hLk
    have hLmR : (0 : ℝ) < Lm := by exact_mod_cast hLm
    have hLmk : (Lm : ℝ) ≤ L k := by exact_mod_cast hL k List.mem_cons_self
    have key : (1 / (L k : ℝ)) * ∑ a ∈ range (L k), pG L d ks (c - posN d k a) -
        (1 / (o : ℝ)) * ∑ b ∈ range o, g b =
        (1 / (L k : ℝ)) * ∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a) +
        ((1 / (L k : ℝ)) * ∑ a ∈ range (L k), g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b) := by
      rw [sum_sub_distrib]; ring
    rw [key]
    have hfirst : |(1 / (L k : ℝ)) * ∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a)| ≤
        ks.length * o / Lm := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L k)]
      calc (1 / (L k : ℝ)) * |∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a)|
          ≤ (1 / (L k : ℝ)) * ∑ a ∈ range (L k), |pG L d ks (c - posN d k a) - g a| := by
            gcongr; exact abs_sum_le_sum_abs _ _
        _ ≤ (1 / (L k : ℝ)) * ∑ _a ∈ range (L k), ((ks.length : ℝ) * o / Lm) := by
            gcongr with a ha
            exact pG_hybrid L ho hLm hper ks _ hLks
        _ = ks.length * o / Lm := by
            rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    have hsecond := LkG.periodic_avg g ho hLk hgper (fun a => pG_nonneg _ _ _ _)
      (fun a => pG_le_one (fun _ _ => ho) _)
    have hsecond' : (o : ℝ) / L k ≤ o / Lm := by
      apply div_le_div_of_nonneg_left (by positivity) hLmR hLmk
    calc _ ≤ |(1 / (L k : ℝ)) * ∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a)| +
          |(1 / (L k : ℝ)) * ∑ a ∈ range (L k), g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b| :=
          abs_add_le _ _
      _ ≤ ks.length * o / Lm + o / Lm := add_le_add hfirst (hsecond.trans hsecond')
      _ = (k :: ks).length * o / Lm := by simp only [List.length_cons]; push_cast; ring
lemma posN_inj_mod {d : ℕ} (hd : Odd d) (k : ℕ) {j j' : ℕ}
    (h : (posN d k j : ZMod d) = posN d k j') : j % orderOf (4 : ZMod d) = j' % orderOf (4 : ZMod d) := by
  have hd0 : 0 < d := hd.pos
  have h2 : IsOfFinOrder (2 : ZMod d) := LkG.isOfFinOrder_two hd
  have h4 : IsOfFinOrder (4 : ZMod d) := by
    have := h2.pow (n := 2); norm_num at this; exact this
  have hu2 : IsUnit (2 : ZMod d) := h2.isUnit
  rw [posN_cast hd0, posN_cast hd0, neg_inj] at h
  have key : (4 : ZMod d) ^ j = 4 ^ j' ∨ (4 : ZMod d) ^ (j + 1) = 4 ^ (j' + 1) := by
    unfold dZ at h
    split_ifs at h <;> push_cast at h
    · exact Or.inr (neg_inj.mp h)
    · left; exact (hu2.mul_right_inj).mp (neg_inj.mp h)
    · exact Or.inr h
    · left; exact (hu2.mul_right_inj).mp h
  rcases key with e | e
  · exact h4.pow_eq_pow_iff_modEq.mp e
  · exact Nat.ModEq.add_right_cancel' 1 (h4.pow_eq_pow_iff_modEq.mp e)
lemma card_posN_le {d : ℕ} (hd : Odd d) (k L : ℕ) (c : ZMod d) :
    ((range L).filter (fun j => (posN d k j : ZMod d) = c)).card ≤
      L / orderOf (4 : ZMod d) + 1 := by
  set o4 := orderOf (4 : ZMod d)
  set A := (range L).filter (fun j => (posN d k j : ZMod d) = c) with hA
  rcases A.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  · have ha₀' := mem_filter.mp ha₀
    calc A.card ≤ (range (L / o4 + 1)).card := by
          apply card_le_card_of_injOn (fun a => a / o4)
          · intro a ha
            have ha' := mem_filter.mp (mem_coe.mp ha)
            have hal : a < L := mem_range.mp ha'.1
            rw [mem_coe, mem_range]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hal.le)
          · intro a ha b hb hab
            have ha' := mem_filter.mp (mem_coe.mp ha)
            have hb' := mem_filter.mp (mem_coe.mp hb)
            have hma := posN_inj_mod hd k (ha'.2.trans ha₀'.2.symm)
            have hmb := posN_inj_mod hd k (hb'.2.trans ha₀'.2.symm)
            have hab' : a / o4 = b / o4 := hab
            rw [← Nat.div_add_mod a o4, ← Nat.div_add_mod b o4, hab', hma, hmb]
      _ = L / o4 + 1 := card_range _
theorem pG_atom {d : ℕ} (hd : Odd d) (L : ℕ → ℕ) {Lm : ℕ} (hLm : 0 < Lm) :
    ∀ (ks : List ℕ) (k : ℕ) (c : ZMod d), (∀ k' ∈ k :: ks, Lm ≤ L k') →
      pG L d (k :: ks) c ≤ 1 / (orderOf (4 : ZMod d) : ℝ) + 1 / Lm
  | [], k, c, hL => by
    have hLk : 0 < L k := lt_of_lt_of_le hLm (hL k List.mem_cons_self)
    rw [pG_cons hLk]
    have hsum : ∑ j ∈ range (L k), pG L d [] (c - posN d k j) =
        ((range (L k)).filter (fun j => (posN d k j : ZMod d) = c)).card := by
      simp only [pG, cntG, List.map_nil, List.prod_nil, Nat.cast_one, div_one]
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : (posN d k j : ZMod d) = c
      · simp [h]
      · rw [if_neg (by intro h'; exact h (sub_eq_zero.mp h').symm), if_neg h]; simp
    rw [hsum]
    have hcard := card_posN_le hd k (L k) c
    have ho4 : 0 < orderOf (4 : ZMod d) := by
      have h2 := LkG.isOfFinOrder_two hd
      have := h2.pow (n := 2); norm_num at this; exact this.orderOf_pos
    have hlR : (0 : ℝ) < L k := by exact_mod_cast hLk
    have hoR : (0 : ℝ) < orderOf (4 : ZMod d) := by exact_mod_cast ho4
    have h1 : (((range (L k)).filter (fun j => (posN d k j : ZMod d) = c)).card : ℝ) ≤
        (L k : ℝ) / orderOf (4 : ZMod d) + 1 := by
      calc _ ≤ ((L k / orderOf (4 : ZMod d) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = ((L k / orderOf (4 : ZMod d) : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ _ := by gcongr; exact Nat.cast_div_le
    have hLmk : (Lm : ℝ) ≤ L k := by exact_mod_cast hL k List.mem_cons_self
    have hLmR : (0 : ℝ) < Lm := by exact_mod_cast hLm
    calc 1 / (L k : ℝ) * _ ≤ 1 / (L k : ℝ) * ((L k : ℝ) / orderOf (4 : ZMod d) + 1) := by gcongr
      _ = 1 / orderOf (4 : ZMod d) + 1 / L k := by field_simp
      _ ≤ _ := by gcongr
  | k' :: ks, k, c, hL => by
    have hLk : 0 < L k := lt_of_lt_of_le hLm (hL k List.mem_cons_self)
    rw [pG_cons hLk]
    have hlR : (0 : ℝ) < L k := by exact_mod_cast hLk
    calc 1 / (L k : ℝ) * ∑ j ∈ range (L k), pG L d (k' :: ks) (c - posN d k j)
        ≤ 1 / (L k : ℝ) * ∑ _j ∈ range (L k),
            (1 / (orderOf (4 : ZMod d) : ℝ) + 1 / Lm) := by
          gcongr with j _
          exact pG_atom hd L hLm ks k' _ fun x hx => hL x (List.mem_cons_of_mem _ hx)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
def Kbar (o : ℕ) : ℝ := if o % 2 = 1 then 3 / 2 else 2
lemma ord_eq_orderOf (d : ℕ) : ord d = orderOf (2 : ZMod d) := by
  unfold ord
  split_ifs with h
  · subst h
    exact (orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)).symm
  · rfl
lemma inv_ord4_le {d : ℕ} (hd : Odd d) :
    1 / (orderOf (4 : ZMod d) : ℝ) ≤ Kbar (ord d) / ord d := by
  have h2 := LkG.isOfFinOrder_two hd
  have ho := h2.orderOf_pos
  rw [ord_eq_orderOf]
  have e4 : (4 : ZMod d) = 2 ^ 2 := by norm_num
  rw [e4, orderOf_pow' _ two_ne_zero]
  set o := orderOf (2 : ZMod d)
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  unfold Kbar
  rcases Nat.even_or_odd o with he | hodd
  · have hg : Nat.gcd o 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp he)
    have hm : o % 2 ≠ 1 := by rw [Nat.even_iff] at he; omega
    rw [hg, if_neg hm, Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num)]
    push_cast
    rw [div_div_eq_mul_div, le_div_iff₀ hoR]
    field_simp
    rfl
  · have hg : Nat.gcd o 2 = 1 := by
      rw [Nat.gcd_comm]; exact (Nat.coprime_two_left.mpr hodd)
    have hm : o % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hg, Nat.div_one, if_pos hm]
    gcongr
    norm_num
end
end Goldbach.Lk4T
end

section
namespace Goldbach.Lk4T
open Finset
def pk (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ r ∈ range n, f r * 2 ^ (w * r)
lemma pk_add (w : ℕ) (f : ℕ → ℕ) (m n : ℕ) :
    pk w f (m + n) = pk w f m + 2 ^ (w * m) * pk w (fun r => f (m + r)) n := by
  unfold pk
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [mul_add, pow_add]
  ring
lemma pk_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ r < n, f r = g r) : pk w f n = pk w g n :=
  sum_congr rfl fun r hr => by rw [h r (mem_range.mp hr)]
lemma pk_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ r < n, f r < 2 ^ w) : pk w f n < 2 ^ (w * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih (fun r hr => hf r (by omega))
    have h2 := hf n (by omega)
    unfold pk at h1 ⊢
    rw [sum_range_succ]
    have e : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [e]
    calc ∑ x ∈ range n, f x * 2 ^ (w * x) + f n * 2 ^ (w * n)
        < 2 ^ (w * n) + f n * 2 ^ (w * n) := by omega
      _ = (f n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
lemma pk_mod_div {w m n : ℕ} {f : ℕ → ℕ} (hf : ∀ r < m, f r < 2 ^ w) :
    pk w f (m + n) % 2 ^ (w * m) = pk w f m ∧
      pk w f (m + n) / 2 ^ (w * m) = pk w (fun r => f (m + r)) n := by
  rw [pk_add]
  have hlt := pk_lt hf
  have hpos : 0 < 2 ^ (w * m) := by positivity
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
lemma pk_extend {w n m : ℕ} {f : ℕ → ℕ} (hnm : n ≤ m) (h0 : ∀ r, n ≤ r → r < m → f r = 0) :
    pk w f m = pk w f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pk_add]
  have : pk w (fun r => f (n + r)) k = 0 := by
    unfold pk
    exact sum_eq_zero fun r hr => by
      dsimp only
      rw [h0 (n + r) (by omega) (by simp at hr; omega), zero_mul]
  rw [this, mul_zero, add_zero]
lemma pk_one (w : ℕ) (f : ℕ → ℕ) : pk w f 1 = f 0 := by simp [pk]
lemma pk_fadd (w n : ℕ) (f g : ℕ → ℕ) : pk w (fun r => f r + g r) n = pk w f n + pk w g n := by
  unfold pk
  rw [← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring
lemma pk_smul (w n c : ℕ) (f : ℕ → ℕ) : pk w (fun r => c * f r) n = c * pk w f n := by
  unfold pk
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by ring
lemma pk_zero_fun (w n : ℕ) : pk w (fun _ => 0) n = 0 := by simp [pk]
lemma pk_le_mul {w n B : ℕ} {f : ℕ → ℕ} (hf : ∀ r < n, f r ≤ B) :
    pk w f n ≤ B * pk w (fun _ => 1) n := by
  unfold pk
  rw [mul_sum]
  exact sum_le_sum fun r hr => by
    have := hf r (mem_range.mp hr)
    rw [one_mul]
    exact Nat.mul_le_mul_right _ this
lemma rep_eq (w n : ℕ) : pk w (fun _ => 1) n * (2 ^ w - 1) + 1 = 2 ^ (w * n) := by
  have hX : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    unfold pk at ih ⊢
    rw [sum_range_succ, one_mul, add_mul]
    have e : 2 ^ (w * (n + 1)) = 2 ^ (w * n) * 2 ^ w := by rw [mul_add, mul_one, pow_add]
    rw [e]
    have e2 : 2 ^ (w * n) * (2 ^ w - 1) + 2 ^ (w * n) = 2 ^ (w * n) * 2 ^ w := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hX]
    omega
lemma rep_div (w n : ℕ) (hw : 1 ≤ w) :
    (2 ^ (w * n) - 1) / (2 ^ w - 1) = pk w (fun _ => 1) n := by
  have h := rep_eq w n
  have hX : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)
lemma pk_lt_rep {w n B : ℕ} {f : ℕ → ℕ} (hn : 0 < n) (hB : B + 2 ≤ 2 ^ w)
    (hf : ∀ r < n, f r ≤ B) : pk w f n < 2 ^ (w * n) - 1 := by
  have h1 := pk_le_mul (w := w) hf
  have h2 := rep_eq w n
  have hR : 1 ≤ pk w (fun _ => 1) n := by
    unfold pk
    calc 1 = 1 * 2 ^ (w * 0) := by simp
      _ ≤ ∑ r ∈ range n, 1 * 2 ^ (w * r) :=
          single_le_sum (f := fun r => 1 * 2 ^ (w * r)) (fun _ _ => Nat.zero_le _)
            (mem_range.mpr hn)
  have h3 : B * pk w (fun _ => 1) n < (2 ^ w - 1) * pk w (fun _ => 1) n :=
    Nat.mul_lt_mul_of_pos_right (by omega) hR
  rw [mul_comm (2 ^ w - 1)] at h3
  omega
lemma pk_lane {w n : ℕ} {h : ℕ → ℕ} (hh : ∀ r < n, h r < 2 ^ w) {r : ℕ} (hr : r < n) :
    pk w h n / 2 ^ (w * r) % 2 ^ w = h r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = r + (1 + m) := ⟨n - r - 1, by omega⟩
  rw [(pk_mod_div (n := 1 + m) (fun i hi => hh i (by omega))).2]
  have := (pk_mod_div (w := w) (m := 1) (n := m) (f := fun i => h (r + i))
    (fun i hi => hh (r + i) (by omega))).1
  rw [mul_one] at this
  rw [this, pk_one, add_zero]
lemma testBit_pk {w n : ℕ} {h : ℕ → ℕ} (hh : ∀ r < n, h r < 2 ^ w) {r i : ℕ} (hr : r < n)
    (hi : i < w) : (pk w h n).testBit (i + w * r) = (h r).testBit i := by
  rw [← pk_lane hh hr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hi]
def gchk (w n a b : ℕ) : Bool :=
  decide ((a + 2 ^ (w - 1) * ((2 ^ (w * n) - 1) / (2 ^ w - 1)) - b) &&&
    (2 ^ (w - 1) * ((2 ^ (w * n) - 1) / (2 ^ w - 1))) =
    2 ^ (w - 1) * ((2 ^ (w * n) - 1) / (2 ^ w - 1)))
theorem gchk_sound {w n : ℕ} (hw : 1 ≤ w) {f g : ℕ → ℕ} (hf : ∀ r < n, f r < 2 ^ (w - 1))
    (hg : ∀ r < n, g r < 2 ^ (w - 1)) (h : gchk w n (pk w f n) (pk w g n) = true) :
    ∀ r < n, g r ≤ f r := by
  set c := 2 ^ (w - 1) with hc
  have hc2 : 2 ^ w = c + c := by
    rw [hc, ← two_mul, ← pow_succ']; congr 1; omega
  have hG : c * ((2 ^ (w * n) - 1) / (2 ^ w - 1)) = pk w (fun _ => c) n := by
    rw [rep_div w n hw, ← pk_smul]; simp
  unfold gchk at h
  rw [← hc, hG, decide_eq_true_eq] at h
  set H : ℕ → ℕ := fun r => f r + c - g r with hH
  have hsum : pk w f n + pk w (fun _ => c) n = pk w H n + pk w g n := by
    rw [← pk_fadd, ← pk_fadd]
    exact pk_congr fun r hr => by have := hg r hr; simp only [hH]; omega
  rw [hsum, Nat.add_sub_cancel] at h
  have hHl : ∀ r < n, H r < 2 ^ w := fun r hr => by
    have := hf r hr; simp only [hH]; omega
  have hc0 : 0 < c := by positivity
  have hcl : ∀ r < n, (fun _ => c) r < 2 ^ w := fun r _ => by simp only; omega
  intro r hr
  have hb := congrArg (fun x => x.testBit (w - 1 + w * r)) h
  simp only [Nat.testBit_and] at hb
  rw [testBit_pk hHl hr (by omega), testBit_pk hcl hr (by omega), hc,
    Nat.testBit_two_pow_self] at hb
  have hge := Nat.ge_two_pow_of_testBit (by simpa using hb)
  rw [← hc] at hge
  simp only [hH] at hge
  have := hg r hr
  omega
lemma list_sum_range (o : ℕ) (F : ℕ → ℕ) : ((List.range o).map F).sum = ∑ j ∈ range o, F j := by
  induction o with
  | zero => simp
  | succ o ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
lemma sum_pow_eq_pk (w d o : ℕ) (p : ℕ → ℕ) (hp : ∀ j, p j < d) :
    ∑ j ∈ range o, 2 ^ (w * p j) = pk w (fun x => ((range o).filter (fun j => p j = x)).card) d := by
  unfold pk
  rw [← sum_fiberwise_of_maps_to (s := range o) (t := range d) (g := p)
    (fun j _ => mem_range.mpr (hp j))]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [card_eq_sum_ones, sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2, one_mul]
lemma card_filter_lt (o x : ℕ) (p : ℕ → ℕ) : ((range o).filter (fun j => p j = x)).card ≤ o :=
  (card_filter_le _ _).trans (card_range o).le
def baseW (w d o k : ℕ) : ℕ := ((List.range o).map fun j => 2 ^ (w * posN d k j)).sum
lemma base_sound (w d o k : ℕ) : baseW w d o k = ∑ j ∈ range o, 2 ^ (w * posN d k j) := by
  unfold baseW
  rw [list_sum_range]
lemma sum_range_zmod {R : Type*} [AddCommMonoid R] {d : ℕ} (hd : 0 < d) (F : ℕ → R) (c : ZMod d) :
    ∑ y ∈ range d, (if (y : ZMod d) = c then F y else 0) = F c.val := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [sum_eq_single c.val]
  · simp
  · intro y hy hne
    rw [if_neg]
    intro h
    apply hne
    rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hy)]
  · intro h
    exact absurd (mem_range.mpr (ZMod.val_lt c)) h
lemma natCast_inj_lt {d a b : ℕ} (ha : a < d) (hb : b < d) (h : (a : ZMod d) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
lemma pow_mod_period {M d : ℕ} {Y : ZMod M} (hY : Y ^ d = 1) (n : ℕ) : Y ^ n = Y ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hY, one_pow, one_mul]
theorem prod_step {w d o M : ℕ} (hd : 0 < d) (hM : M + 1 = 2 ^ (w * d)) (p : ℕ → ℕ)
    (hp : ∀ j, p j < d) (g : ZMod d → ℕ) :
    (((∑ j ∈ range o, 2 ^ (w * p j)) * pk w (fun r => g r) d : ℕ) : ZMod M) =
      ((pk w (fun r => ∑ j ∈ range o, g ((r : ZMod d) - (p j : ZMod d))) d : ℕ) : ZMod M) := by
  unfold pk
  push_cast
  simp only [pow_mul]
  set Y : ZMod M := (2 : ZMod M) ^ w with hYdef
  have hY : Y ^ d = 1 := by
    rw [hYdef, ← pow_mul]
    have : ((2 ^ (w * d) : ℕ) : ZMod M) = 1 := by
      rw [← hM, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
    exact_mod_cast this
  rw [sum_mul]
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s := range d) (t := range o)]
  refine sum_congr rfl fun j _ => ?_
  have hpj := hp j
  refine sum_nbij' (fun y => (p j + y) % d) (fun r => (r + d - p j) % d) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact mem_range.mpr (Nat.mod_lt _ hd)
  · intro r _; exact mem_range.mpr (Nat.mod_lt _ hd)
  · intro y hy
    apply natCast_inj_lt (Nat.mod_lt _ hd) (mem_range.mp hy)
    have hle : p j ≤ (p j + y) % d + d := by omega
    simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self]
    ring
  · intro r hr
    apply natCast_inj_lt (Nat.mod_lt _ hd) (mem_range.mp hr)
    have hle : p j ≤ r + d := by omega
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
    ring
  · intro y _
    have e1 : (((p j + y) % d : ℕ) : ZMod d) - (p j : ZMod d) = (y : ZMod d) := by
      rw [ZMod.natCast_mod]; push_cast; ring
    simp only [e1]
    rw [← pow_mod_period hY (p j + y), pow_add]
    ring
def lawP (w d : ℕ) (base : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | k :: ks => base k * lawP w d base ks % (2 ^ (w * d) - 1)
theorem lawP_eq {w d o : ℕ} (hd : 0 < d) (ho : 1 ≤ o) (base : ℕ → ℕ)
    (hb : ∀ k, base k = ∑ j ∈ range o, 2 ^ (w * posN d k j)) :
    ∀ ks : List ℕ, o ^ ks.length + 2 ≤ 2 ^ w →
      lawP w d base ks = pk w (fun r => lawZ d o ks r) d
  | [], _ => by
    simp only [lawP, lawZ, cntG]
    unfold pk
    have h := sum_range_zmod hd (fun r => 2 ^ (w * r)) (0 : ZMod d)
    simp only [ite_mul, one_mul, zero_mul]
    rw [h]
    have : NeZero d := ⟨hd.ne'⟩
    simp [ZMod.val_zero]
  | k :: ks, hw => by
    have hw' : o ^ ks.length + 2 ≤ 2 ^ w := by
      have : o ^ ks.length ≤ o ^ (k :: ks).length :=
        Nat.pow_le_pow_right ho (by simp)
      omega
    simp only [lawP]
    rw [hb k, lawP_eq hd ho base hb ks hw']
    have hM : (2 ^ (w * d) - 1) + 1 = 2 ^ (w * d) := Nat.sub_add_cancel Nat.one_le_two_pow
    have hlt : pk w (fun r => lawZ d o (k :: ks) r) d < 2 ^ (w * d) - 1 :=
      pk_lt_rep hd hw (fun r _ => lawZ_le d o (k :: ks) _)
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.natCast_eq_natCast_iff',
      prod_step hd hM (posN d k) (posN_lt hd k) (lawZ d o ks)]
    rfl
def comb (o : ℕ) (law : List ℕ → ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) : ℕ :=
  (tab.map fun e => sel e.2 * (2 ^ (4 - e.1.length) * o ^ (4 - e.1.length)) * law e.1).sum
def combF (d o : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) (r : ℕ) : ℕ :=
  (tab.map fun e => sel e.2 * (2 ^ (4 - e.1.length) * o ^ (4 - e.1.length)) *
    lawZ d o e.1 r).sum
def combB (o : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) : ℕ :=
  (tab.map fun e => sel e.2 * (2 ^ (4 - e.1.length) * o ^ (4 - e.1.length)) *
    o ^ e.1.length).sum
lemma comb_pk {w d o : ℕ} {law : List ℕ → ℕ} (sel : ℕ × ℕ → ℕ) :
    ∀ tab : List (List ℕ × ℕ × ℕ), (∀ e ∈ tab, law e.1 = pk w (fun r => lawZ d o e.1 r) d) →
      comb o law tab sel = pk w (combF d o tab sel) d
  | [], _ => by unfold pk; simp [comb, combF]
  | e :: tab, h => by
    have ih := comb_pk sel tab (fun e he => h e (List.mem_cons_of_mem _ he))
    unfold comb combF at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih, h e List.mem_cons_self, ← pk_smul, ← pk_fadd]
lemma combF_le (d o : ℕ) (sel : ℕ × ℕ → ℕ) (r : ℕ) :
    ∀ tab : List (List ℕ × ℕ × ℕ), combF d o tab sel r ≤ combB o tab sel
  | [] => by simp [combF, combB]
  | e :: tab => by
    have ih := combF_le d o sel r tab
    unfold combF combB at *
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (lawZ_le d o e.1 _)) ih
def W : ℕ := 96
def lawsOf (d o : ℕ) : List ℕ → ℕ := lawP W d (fun k => baseW W d o k)
def exCheck (d o : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (Bp Bn : ℕ) : Bool :=
  gchk W d (comb o (lawsOf d o) tab Prod.fst + Bn * ((2 ^ (W * d) - 1) / (2 ^ W - 1)))
    (comb o (lawsOf d o) tab Prod.snd + Bp * ((2 ^ (W * d) - 1) / (2 ^ W - 1))) &&
  decide (combB o tab Prod.fst + Bn < 2 ^ (W - 1)) &&
  decide (combB o tab Prod.snd + Bp < 2 ^ (W - 1))
lemma lawsOf_eq {d o : ℕ} (hd : 0 < d) (ho : 1 ≤ o) (ho4 : o ^ 4 + 2 ≤ 2 ^ W) (ks : List ℕ)
    (hks : ks.length ≤ 4) : lawsOf d o ks = pk W (fun r => lawZ d o ks r) d := by
  refine lawP_eq hd ho _ (fun k => base_sound W d o k) ks ?_
  have : o ^ ks.length ≤ o ^ 4 := Nat.pow_le_pow_right ho hks
  omega
lemma comb_rep {d o : ℕ} (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ)
    (law : List ℕ → ℕ) (h : ∀ e ∈ tab, law e.1 = pk W (fun r => lawZ d o e.1 r) d) (B : ℕ) :
    comb o law tab sel + B * ((2 ^ (W * d) - 1) / (2 ^ W - 1)) =
      pk W (fun r => combF d o tab sel r + B) d := by
  rw [comb_pk sel tab h, rep_div W d (by norm_num [W]), ← pk_smul, pk_fadd]
  simp
theorem exCheck_sound {d o : ℕ} {tab : List (List ℕ × ℕ × ℕ)} {Bp Bn : ℕ} (hd : 0 < d)
    (ho : 1 ≤ o) (ho4 : o ^ 4 + 2 ≤ 2 ^ W) (htab : ∀ e ∈ tab, e.1.length ≤ 4)
    (h : exCheck d o tab Bp Bn = true) :
    ∀ r < d, combF d o tab Prod.snd r + Bp ≤ combF d o tab Prod.fst r + Bn := by
  unfold exCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hb1⟩, hb2⟩ := h
  have hlaw : ∀ e ∈ tab, lawsOf d o e.1 = pk W (fun r => lawZ d o e.1 r) d :=
    fun e he => lawsOf_eq hd ho ho4 e.1 (htab e he)
  rw [comb_rep tab _ _ hlaw, comb_rep tab _ _ hlaw] at hc
  exact gchk_sound (by norm_num [W])
    (fun r _ => by have := combF_le d o Prod.fst r tab; omega)
    (fun r _ => by have := combF_le d o Prod.snd r tab; omega) hc
lemma pk_tile (w d : ℕ) (f : ℕ → ℕ) :
    ∀ q : ℕ, pk w f d * ∑ i ∈ range q, (2 ^ (w * d)) ^ i = pk w (fun r => f (r % d)) (d * q)
  | 0 => by simp [pk]
  | q + 1 => by
    rw [sum_range_succ, mul_add, pk_tile w d f q, Nat.mul_succ, pk_add]
    congr 1
    rw [mul_comm (pk w f d), ← pow_mul, show w * d * q = w * (d * q) by ring]
    congr 1
    exact pk_congr fun r hr => by rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hr]
lemma tile_eq {w d Q : ℕ} (hw : 1 ≤ w) (hd : 0 < d) (hdQ : d ∣ Q) (f : ℕ → ℕ) :
    pk w f d * ((2 ^ (w * Q) - 1) / (2 ^ (w * d) - 1)) = pk w (fun r => f (r % d)) Q := by
  obtain ⟨q, rfl⟩ := hdQ
  have h2 : 2 ≤ 2 ^ (w * d) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w * d) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) hd.ne'))
  rw [show 2 ^ (w * (d * q)) = (2 ^ (w * d)) ^ q by rw [← pow_mul, mul_assoc],
    ← Nat.geomSum_eq h2 q, pk_tile]
def jtSum (Q Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (sel : ℕ × ℕ → ℕ) : ℕ :=
  (rows.map fun x => Tj / (x.2.1 ^ 4 * x.2.2) *
    (comb x.2.1 (lawsOf x.1 x.2.1) tab sel * ((2 ^ (W * Q) - 1) / (2 ^ (W * x.1) - 1)))).sum
def jtF (Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (sel : ℕ × ℕ → ℕ) (r : ℕ) : ℕ :=
  (rows.map fun x => Tj / (x.2.1 ^ 4 * x.2.2) * combF x.1 x.2.1 tab sel (r % x.1)).sum
def jtB (Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (sel : ℕ × ℕ → ℕ) : ℕ :=
  (rows.map fun x => Tj / (x.2.1 ^ 4 * x.2.2) * combB x.2.1 tab sel).sum
def jtCheck (Q Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (Bp Bn : ℕ) : Bool :=
  gchk W Q (jtSum Q Tj rows tab Prod.fst + Bn * ((2 ^ (W * Q) - 1) / (2 ^ W - 1)))
    (jtSum Q Tj rows tab Prod.snd + Bp * ((2 ^ (W * Q) - 1) / (2 ^ W - 1))) &&
  decide (jtB Tj rows tab Prod.fst + Bn < 2 ^ (W - 1)) &&
  decide (jtB Tj rows tab Prod.snd + Bp < 2 ^ (W - 1))
def jtRowOK (Q : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  0 < x.1 ∧ x.1 ∣ Q ∧ 1 ≤ x.2.1 ∧ x.2.1 ^ 4 + 2 ≤ 2 ^ W
lemma jtSum_pk {Q Tj : ℕ} (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ)
    (htab : ∀ e ∈ tab, e.1.length ≤ 4) :
    ∀ rows : List (ℕ × ℕ × ℕ), (∀ x ∈ rows, jtRowOK Q x) →
      jtSum Q Tj rows tab sel = pk W (jtF Tj rows tab sel) Q
  | [], _ => by unfold pk; simp [jtSum, jtF]
  | x :: rows, h => by
    have ih := jtSum_pk (Q := Q) (Tj := Tj) tab sel htab rows
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨h1, h2, h4, h6⟩ := h x List.mem_cons_self
    have hlaw : ∀ e ∈ tab, lawsOf x.1 x.2.1 e.1 = pk W (fun r => lawZ x.1 x.2.1 e.1 r) x.1 :=
      fun e he => lawsOf_eq h1 h4 h6 e.1 (htab e he)
    unfold jtSum jtF at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih, comb_pk sel tab hlaw, tile_eq (by norm_num [W]) h1 h2, ← pk_smul, ← pk_fadd]
lemma jtF_le (Tj : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) (r : ℕ) :
    ∀ rows : List (ℕ × ℕ × ℕ), jtF Tj rows tab sel r ≤ jtB Tj rows tab sel
  | [] => by simp [jtF, jtB]
  | x :: rows => by
    have ih := jtF_le Tj tab sel r rows
    unfold jtF jtB at *
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (combF_le _ _ _ _ _)) ih
theorem jtCheck_sound {Q Tj : ℕ} {rows : List (ℕ × ℕ × ℕ)} {tab : List (List ℕ × ℕ × ℕ)}
    {Bp Bn : ℕ} (htab : ∀ e ∈ tab, e.1.length ≤ 4)
    (hrows : ∀ x ∈ rows, jtRowOK Q x) (h : jtCheck Q Tj rows tab Bp Bn = true) :
    ∀ r < Q, jtF Tj rows tab Prod.snd r + Bp ≤ jtF Tj rows tab Prod.fst r + Bn := by
  unfold jtCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hb1⟩, hb2⟩ := h
  have e : ∀ (sel : ℕ × ℕ → ℕ) (B : ℕ), jtSum Q Tj rows tab sel +
      B * ((2 ^ (W * Q) - 1) / (2 ^ W - 1)) = pk W (fun r => jtF Tj rows tab sel r + B) Q := by
    intro sel B
    rw [jtSum_pk tab sel htab rows hrows, rep_div W Q (by norm_num [W]), ← pk_smul, pk_fadd]
    simp
  rw [e, e] at hc
  exact gchk_sound (by norm_num [W])
    (fun r _ => by have := jtF_le Tj tab Prod.fst r rows; omega)
    (fun r _ => by have := jtF_le Tj tab Prod.snd r rows; omega) hc
def tab0 : List (List ℕ × ℕ × ℕ) :=
  [([1, 1, 1, 1], 36000000, 0), ([0, 1, 1, 1], 33857984, 0), ([0, 0, 1, 1], 211139520, 0),
   ([0, 0, 0, 1], 138003120, 0), ([0, 0, 0, 0], 11215920, 0), ([0, 0, 0], 0, 7312848),
   ([0, 0, 1], 0, 6647520), ([0, 1, 1], 0, 15923520), ([1, 1, 1], 0, 6930384),
   ([0, 0], 0, 979092), ([0, 1], 0, 1459536), ([1, 1], 0, 98736), ([0, 2], 0, 150816),
   ([0, 3], 0, 180612), ([1, 3], 0, 98880)]
def tab1 : List (List ℕ × ℕ × ℕ) :=
  [([0, 0, 0, 0], 48000000, 0), ([0, 0, 0, 1], 33857984, 0), ([0, 0, 1, 1], 158354640, 0),
   ([0, 1, 1, 1], 184004160, 0), ([1, 1, 1, 1], 11215920, 0), ([1, 1, 1], 0, 5484636),
   ([0, 1, 1], 0, 6647520), ([0, 0, 1], 0, 21231360), ([0, 0, 0], 0, 5197788),
   ([1, 1], 0, 1305456), ([0, 1], 0, 1094652), ([0, 0], 0, 98736), ([1, 3], 0, 113112),
   ([1, 2], 0, 240816), ([0, 2], 0, 74160)]
def tab2 : List (List ℕ × ℕ × ℕ) :=
  [([1, 1, 1, 1], 48000000, 0), ([0, 1, 1, 1], 33857984, 0), ([0, 0, 1, 1], 158354640, 0),
   ([0, 0, 0, 1], 184004160, 0), ([0, 0, 0, 0], 11215920, 0), ([0, 0, 0], 0, 5484636),
   ([0, 0, 1], 0, 6647520), ([0, 1, 1], 0, 21231360), ([1, 1, 1], 0, 5197788),
   ([0, 0], 0, 1305456), ([0, 1], 0, 1094652), ([1, 1], 0, 98736), ([0, 2], 0, 113112),
   ([0, 3], 0, 240816), ([1, 3], 0, 74160)]
def tabOf (t : ℕ) : List (List ℕ × ℕ × ℕ) := if t = 0 then tab0 else if t = 1 then tab1 else tab2
def E18 : ℕ := 10 ^ 18
def SS (o : ℕ) : ℕ := 400000000 * o ^ 4
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b
def hden (ps : List ℕ) : ℕ := (ps.map fun p => p - 2).prod
def oOf (p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else p
def isPr (p : ℕ) : Bool := decide (2 ≤ p) && decide (p < 2116) &&
  (List.range 46).all fun m => decide (m < 2) || decide (m = p) || decide (p % m ≠ 0)
def sortedLt : List ℕ → Bool
  | a :: b :: l => decide (a < b) && sortedLt (b :: l)
  | _ => true
def primesOK (ps : List ℕ) : Bool := sortedLt ps && ps.all fun p => isPr p && decide (3 < p)
def modOK (d : ℕ) (ps : List ℕ) (p : ℕ) : Bool :=
  primesOK ps && decide (ps.prod = d) && decide (0 < p) && decide (2 ^ p % d = 1 % d) &&
  decide (oOf p ^ 4 + 2 ≤ 2 ^ W)
structure XRow where
  d : ℕ
  ps : List ℕ
  p : ℕ
  zp : List ℕ
  zn : List ℕ
def exRow (x : XRow) : Bool :=
  modOK x.d x.ps x.p && decide (5005 % x.d ≠ 0) &&
  (List.range 3).all fun t =>
    exCheck x.d (oOf x.p) (tabOf t)
      (cdiv (x.zp.getD t 0 * hden x.ps * SS (oOf x.p)) E18)
      (x.zn.getD t 0 * hden x.ps * SS (oOf x.p) / E18)
structure JRow where
  d : ℕ
  ps : List ℕ
  p : ℕ
def jtRows (js : List JRow) : List (ℕ × ℕ × ℕ) := js.map fun x => (x.d, oOf x.p, hden x.ps)
def TJ : ℕ := 1202850000
def jointOK (js : List JRow) (jzp jzn : List ℕ) : Bool :=
  js.all (fun x => modOK x.d x.ps x.p && decide (5005 % x.d = 0) &&
    decide (TJ % (oOf x.p ^ 4 * hden x.ps) = 0)) &&
  (List.range 3).all fun t => jtCheck 5005 TJ (jtRows js) (tabOf t)
    (cdiv (jzp.getD t 0 * (TJ * 400000000)) E18) (jzn.getD t 0 * (TJ * 400000000) / E18)
def sumZ (xs : List XRow) (t : ℕ) (sel : XRow → List ℕ) : ℕ := (xs.map fun x => (sel x).getD t 0).sum
def certNum (t : ℕ) : ℕ := if t = 0 then 965203173948000000 else 970097235864000000
def totalOK (xs : List XRow) (jzp jzn : List ℕ) : Bool := (List.range 3).all fun t =>
  decide (jzn.getD t 0 + sumZ xs t XRow.zn + certNum t ≤ jzp.getD t 0 + sumZ xs t XRow.zp)
def retTerm (ps : List ℕ) (p : ℕ) : ℕ :=
  if p % 2 = 1 then E18 * 3 / (2 * p * hden ps) else E18 * 2 / (p * hden ps)
def retOK (js : List JRow) (xs : List XRow) : Bool :=
  decide (1929457926362000000 ≤ (js.map fun x => retTerm x.ps x.p).sum +
    (xs.map fun x => retTerm x.ps x.p).sum)
end Goldbach.Lk4T
end

section
namespace Goldbach.Lk4T
set_option maxRecDepth 100000 in
def jRows : List JRow :=
  [⟨1, [], 1⟩,
   ⟨5, [5], 4⟩,
   ⟨7, [7], 3⟩,
   ⟨11, [11], 10⟩,
   ⟨13, [13], 12⟩,
   ⟨35, [5, 7], 12⟩,
   ⟨55, [5, 11], 20⟩,
   ⟨65, [5, 13], 12⟩,
   ⟨77, [7, 11], 30⟩,
   ⟨91, [7, 13], 12⟩,
   ⟨143, [11, 13], 60⟩,
   ⟨385, [5, 7, 11], 60⟩,
   ⟨455, [5, 7, 13], 12⟩,
   ⟨715, [5, 11, 13], 60⟩,
   ⟨1001, [7, 11, 13], 60⟩,
   ⟨5005, [5, 7, 11, 13], 60⟩]
set_option maxRecDepth 100000 in
def jzP : List ℕ := [950333734710463881, 955169408772471613, 955169408772471613]
set_option maxRecDepth 100000 in
def jzN : List ℕ := [0, 0, 0]
set_option maxRecDepth 100000 in
theorem joint_ok : jointOK jRows jzP jzN = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs00 : List XRow :=
  [⟨17, [17], 8, [3054464427083333, 3054792239583333, 3054792239583333], [0, 0, 0]⟩,
   ⟨19, [19], 18, [2662401398997642, 2674365235572052, 2674365235572052], [0, 0, 0]⟩,
   ⟨23, [23], 11, [1740316115409759, 1749238653878052, 1749238653878052], [0, 0, 0]⟩,
   ⟨29, [29], 28, [1099903862395298, 1103416559226865, 1103416559226865], [0, 0, 0]⟩,
   ⟨31, [31], 5, [0, 0, 0], [29676413793104, 29523310344828, 29523310344828]⟩,
   ⟨37, [37], 36, [665051569436279, 667091932392710, 667091932392710], [0, 0, 0]⟩,
   ⟨41, [41], 20, [515133587179487, 517840636410256, 517840636410256], [0, 0, 0]⟩,
   ⟨43, [43], 14, [395580421572312, 399895832021210, 399895832021210], [0, 0, 0]⟩,
   ⟨47, [47], 23, [403794606480108, 405938245656164, 405938245656164], [0, 0, 0]⟩,
   ⟨53, [53], 52, [318657896849261, 319586836015243, 319586836015243], [0, 0, 0]⟩,
   ⟨59, [59], 58, [255412239656503, 257195335025655, 257195335025655], [0, 0, 0]⟩,
   ⟨61, [61], 60, [239336921594475, 240022758945386, 240022758945386], [0, 0, 0]⟩,
   ⟨67, [67], 66, [197180346221271, 198646422003593, 198646422003593], [0, 0, 0]⟩,
   ⟨71, [71], 35, [174971262851493, 175909846204081, 175909846204081], [0, 0, 0]⟩,
   ⟨73, [73], 9, [141285256756205, 141503432274794, 141503432274794], [0, 0, 0]⟩,
   ⟨79, [79], 39, [141006822403083, 141764738230913, 141764738230913], [0, 0, 0]⟩,
   ⟨83, [83], 82, [127682234198718, 128713811424582, 128713811424582], [0, 0, 0]⟩,
   ⟨85, [5, 17], 8, [48117708333333, 48641375000000, 48641375000000], [0, 0, 0]⟩,
   ⟨89, [89], 11, [66798022621091, 66391659573532, 66391659573532], [0, 0, 0]⟩,
   ⟨95, [5, 19], 36, [158151216009037, 158057401153877, 158057401153877], [0, 0, 0]⟩,
   ⟨97, [97], 48, [92096484556479, 92720393768528, 92720393768528], [0, 0, 0]⟩,
   ⟨101, [101], 100, [86159667391030, 86394724185858, 86394724185858], [0, 0, 0]⟩,
   ⟨103, [103], 51, [82556486255160, 83002060368572, 83002060368572], [0, 0, 0]⟩,
   ⟨107, [107], 106, [76380075277226, 77043253823339, 77043253823339], [0, 0, 0]⟩,
   ⟨109, [109], 36, [71981927415184, 72732302699896, 72732302699896], [0, 0, 0]⟩,
   ⟨113, [113], 28, [64108314093977, 64678480184682, 64678480184682], [0, 0, 0]⟩,
   ⟨115, [5, 23], 44, [103888335870240, 103804336924032, 103804336924032], [0, 0, 0]⟩,
   ⟨119, [7, 17], 24, [69364784619341, 69539471347736, 69539471347736], [0, 0, 0]⟩,
   ⟨127, [127], 7, [0, 0, 0], [4917805714286, 4892434285715, 4892434285715]⟩,
   ⟨131, [131], 130, [50770000856700, 51230182101634, 51230182101634], [0, 0, 0]⟩,
   ⟨133, [7, 19], 18, [28415182764463, 38467203098523, 38467203098523], [0, 0, 0]⟩,
   ⟨137, [137], 68, [45595444467060, 45553519890539, 45553519890539], [0, 0, 0]⟩,
   ⟨139, [139], 138, [45051732201317, 45464487095545, 45464487095545], [0, 0, 0]⟩,
   ⟨145, [5, 29], 28, [63459416009790, 61902609509412, 61902609509412], [0, 0, 0]⟩,
   ⟨149, [149], 148, [39336722782833, 39441229630145, 39441229630145], [0, 0, 0]⟩,
   ⟨151, [151], 15, [12758961014168, 12558961014168, 12558961014168], [0, 0, 0]⟩,
   ⟨155, [5, 31], 20, [0, 0, 0], [2870068965518, 2152551724138, 2152551724138]⟩,
   ⟨157, [157], 52, [34255632481581, 34476953401943, 34476953401943], [0, 0, 0]⟩,
   ⟨161, [7, 23], 33, [39856926137334, 40002496946857, 40002496946857], [0, 0, 0]⟩,
   ⟨163, [163], 162, [32687582567406, 32994757848125, 32994757848125], [0, 0, 0]⟩,
   ⟨167, [167], 83, [31213281806224, 31382607959074, 31382607959074], [0, 0, 0]⟩,
   ⟨173, [173], 172, [29125437391659, 29202194099721, 29202194099721], [0, 0, 0]⟩,
   ⟨179, [179], 178, [27073490519553, 27331206304503, 27331206304503], [0, 0, 0]⟩,
   ⟨181, [181], 180, [26594183945304, 26664113060670, 26664113060670], [0, 0, 0]⟩,
   ⟨185, [5, 37], 36, [36797661571624, 35698728591024, 35698728591024], [0, 0, 0]⟩,
   ⟨187, [11, 17], 40, [30648468796296, 30200970879629, 30200970879629], [0, 0, 0]⟩,
   ⟨191, [191], 95, [23832152325856, 23961569143966, 23961569143966], [0, 0, 0]⟩,
   ⟨193, [193], 96, [22862745498382, 22796411504917, 22796411504917], [0, 0, 0]⟩,
   ⟨197, [197], 196, [22429719221297, 22488464790420, 22488464790420], [0, 0, 0]⟩,
   ⟨199, [199], 99, [21946829107742, 22066041883085, 22066041883085], [0, 0, 0]⟩,
   ⟨203, [7, 29], 84, [25366239195221, 25313709169342, 25313709169342], [0, 0, 0]⟩,
   ⟨205, [5, 41], 20, [26937862529914, 28267608205128, 28267608205128], [0, 0, 0]⟩,
   ⟨209, [11, 19], 90, [26492861023696, 26247682143145, 26247682143145], [0, 0, 0]⟩,
   ⟨211, [211], 210, [19449240422019, 19638037505455, 19638037505455], [0, 0, 0]⟩,
   ⟨215, [5, 43], 28, [24705284671359, 24367764786352, 24367764786352], [0, 0, 0]⟩,
   ⟨217, [7, 31], 15, [0, 0, 0], [1978427586207, 1968220689656, 1968220689656]⟩,
   ⟨221, [13, 17], 24, [19472281729330, 18136133207070, 18136133207070], [0, 0, 0]⟩,
   ⟨223, [223], 37, [16354899224951, 16455759136635, 16455759136635], [0, 0, 0]⟩,
   ⟨227, [227], 226, [16792206574658, 16956455553148, 16956455553148], [0, 0, 0]⟩,
   ⟨229, [229], 76, [15417152395675, 15616879083592, 15616879083592], [0, 0, 0]⟩,
   ⟨233, [233], 29, [15474120386558, 15566540415358, 15566540415358], [0, 0, 0]⟩,
   ⟨235, [5, 47], 92, [24136240763703, 24111177757687, 24111177757687], [0, 0, 0]⟩,
   ⟨239, [239], 119, [15194030808292, 15276656746523, 15276656746523], [0, 0, 0]⟩,
   ⟨241, [241], 24, [12734730083552, 12014377340642, 12014377340642], [0, 0, 0]⟩,
   ⟨247, [13, 19], 36, [15641321933936, 13812826522303, 13812826522303], [0, 0, 0]⟩,
   ⟨251, [251], 50, [13386447361644, 13234243252536, 13234243252536], [0, 0, 0]⟩,
   ⟨253, [11, 23], 110, [17544938389194, 17663954754413, 17663954754413], [0, 0, 0]⟩,
   ⟨257, [257], 16, [5133910615808, 5289171415441, 5289171415441], [0, 0, 0]⟩,
   ⟨259, [7, 37], 36, [14378760907527, 14258021434014, 14258021434014], [0, 0, 0]⟩,
   ⟨263, [263], 131, [12539492967580, 12607718385089, 12607718385089], [0, 0, 0]⟩,
   ⟨265, [5, 53], 52, [18389833187561, 18444299627125, 18444299627125], [0, 0, 0]⟩,
   ⟨269, [269], 268, [11997231761756, 12028272300794, 12028272300794], [0, 0, 0]⟩,
   ⟨271, [271], 135, [11807862028834, 11872116435196, 11872116435196], [0, 0, 0]⟩,
   ⟨277, [277], 92, [11081662434707, 11155253702410, 11155253702410], [0, 0, 0]⟩,
   ⟨281, [281], 70, [10750256941423, 10734643832548, 10734643832548], [0, 0, 0]⟩,
   ⟨283, [283], 94, [10535651818865, 10789303175593, 10789303175593], [0, 0, 0]⟩,
   ⟨287, [7, 41], 60, [11765620636910, 11835258988287, 11835258988287], [0, 0, 0]⟩,
   ⟨293, [293], 292, [10106215473814, 10132290716109, 10132290716109], [0, 0, 0]⟩,
   ⟨295, [5, 59], 116, [15199109795447, 15307226357571, 15307226357571], [0, 0, 0]⟩,
   ⟨299, [13, 23], 132, [12084143516896, 12171375511730, 12171375511730], [0, 0, 0]⟩,
   ⟨301, [7, 43], 42, [9295092318379, 9364989156756, 9364989156756], [0, 0, 0]⟩,
   ⟨305, [5, 61], 60, [13893869399455, 13894783779033, 13894783779033], [0, 0, 0]⟩,
   ⟨307, [307], 102, [8949575002864, 8901593661958, 8901593661958], [0, 0, 0]⟩,
   ⟨311, [311], 155, [8958668870711, 9007449940568, 9007449940568], [0, 0, 0]⟩,
   ⟨313, [313], 156, [8777706969278, 8628162663107, 8628162663107], [0, 0, 0]⟩,
   ⟨317, [317], 316, [8629452818530, 8651665031392, 8651665031392], [0, 0, 0]⟩,
   ⟨319, [11, 29], 140, [11073819010048, 11081627225665, 11081627225665], [0, 0, 0]⟩,
   ⟨323, [17, 19], 72, [9358054325022, 9351066532014, 9351066532014], [0, 0, 0]⟩,
   ⟨329, [7, 47], 69, [9284192535046, 9320132636376, 9320132636376], [0, 0, 0]⟩,
   ⟨331, [331], 30, [5121025890052, 5090940486472, 5090940486472], [0, 0, 0]⟩,
   ⟨335, [5, 67], 132, [11738718804917, 11820840243325, 11820840243325], [0, 0, 0]⟩,
   ⟨337, [337], 21, [4920228252048, 4914302578458, 4914302578458], [0, 0, 0]⟩,
   ⟨341, [11, 31], 10, [0, 0, 0], [1913379310345, 1435034482759, 1435034482759]⟩,
   ⟨347, [347], 346, [7163074464549, 7235556096492, 7235556096492], [0, 0, 0]⟩,
   ⟨349, [349], 348, [7115453509063, 7133719803118, 7133719803118], [0, 0, 0]⟩,
   ⟨353, [353], 88, [6782347610497, 6781193638376, 6781193638376], [0, 0, 0]⟩,
   ⟨355, [5, 71], 140, [10462670561130, 10451086625451, 10451086625451], [0, 0, 0]⟩,
   ⟨359, [359], 179, [6718335077181, 6754938280512, 6754938280512], [0, 0, 0]⟩,
   ⟨365, [5, 73], 36, [8486738201908, 8491765454281, 8491765454281], [0, 0, 0]⟩,
   ⟨367, [367], 183, [6427973431364, 6462997509554, 6462997509554], [0, 0, 0]⟩,
   ⟨371, [7, 53], 156, [7350514634184, 7333968139913, 7333968139913], [0, 0, 0]⟩,
   ⟨373, [373], 372, [6226981520663, 6242939653440, 6242939653440], [0, 0, 0]⟩,
   ⟨377, [13, 29], 84, [7471754758633, 7449220253259, 7449220253259], [0, 0, 0]⟩,
   ⟨379, [379], 378, [6001458534024, 6062509207049, 6062509207049], [0, 0, 0]⟩,
   ⟨383, [383], 191, [5900997995466, 5933155628818, 5933155628818], [0, 0, 0]⟩,
   ⟨389, [389], 388, [5724024082041, 5738678211206, 5738678211206], [0, 0, 0]⟩,
   ⟨391, [17, 23], 88, [6147481191313, 6151349736836, 6151349736836], [0, 0, 0]⟩,
   ⟨395, [5, 79], 156, [8432339145576, 8422890664613, 8422890664613], [0, 0, 0]⟩,
   ⟨397, [397], 44, [4674060752317, 4823125212360, 4823125212360], [0, 0, 0]⟩,
   ⟨401, [401], 200, [5273746658646, 5230497613533, 5230497613533], [0, 0, 0]⟩,
   ⟨403, [13, 31], 60, [0, 0, 0], [260915360502, 210746081505, 210746081505]⟩,
   ⟨407, [11, 37], 180, [6699289201663, 6702297159997, 6702297159997], [0, 0, 0]⟩,
   ⟨409, [409], 204, [5056863759935, 5024304062310, 5024304062310], [0, 0, 0]⟩,
   ⟨413, [7, 59], 174, [5862984428592, 5919088195171, 5919088195171], [0, 0, 0]⟩,
   ⟨415, [5, 83], 164, [7605785691412, 7657706435882, 7657706435882], [0, 0, 0]⟩,
   ⟨419, [419], 418, [4907680842216, 4957878414324, 4957878414324], [0, 0, 0]⟩,
   ⟨421, [421], 420, [4885049010990, 4897532468052, 4897532468052], [0, 0, 0]⟩,
   ⟨427, [7, 61], 60, [5263434726930, 5371334476333, 5371334476333], [0, 0, 0]⟩,
   ⟨431, [431], 43, [3550685536682, 3597767515038, 3597767515038], [0, 0, 0]⟩,
   ⟨433, [433], 72, [4394882166360, 4391696971461, 4391696971461], [0, 0, 0]⟩,
   ⟨437, [19, 23], 198, [5374798493172, 5395719787521, 5395719787521], [0, 0, 0]⟩,
   ⟨439, [439], 73, [4408629869606, 4434086395206, 4434086395206], [0, 0, 0]⟩,
   ⟨443, [443], 442, [4389130177639, 4434149353191, 4434149353191], [0, 0, 0]⟩,
   ⟨445, [5, 89], 44, [3856223831883, 3892117562840, 3892117562840], [0, 0, 0]⟩,
   ⟨449, [449], 224, [4184604371328, 4163346767604, 4163346767604], [0, 0, 0]⟩,
   ⟨451, [11, 41], 20, [2296300854700, 1722225641025, 1722225641025], [0, 0, 0]⟩,
   ⟨457, [457], 76, [3943254581059, 3983397830513, 3983397830513], [0, 0, 0]⟩,
   ⟨461, [461], 460, [4072439506778, 4082826292519, 4082826292519], [0, 0, 0]⟩,
   ⟨463, [463], 231, [4034882718184, 4056884132867, 4056884132867], [0, 0, 0]⟩,
   ⟨467, [467], 466, [3948625288294, 3989227527912, 3989227527912], [0, 0, 0]⟩,
   ⟨469, [7, 67], 66, [4373023560461, 4442041636785, 4442041636785], [0, 0, 0]⟩,
   ⟨473, [11, 43], 70, [3952997489564, 3997376247196, 3997376247196], [0, 0, 0]⟩,
   ⟨479, [479], 239, [3769372142973, 3789927754510, 3789927754510], [0, 0, 0]⟩,
   ⟨481, [13, 37], 36, [3739993491647, 3745345447419, 3745345447419], [0, 0, 0]⟩,
   ⟨485, [5, 97], 48, [5200265616539, 5001800936501, 5001800936501], [0, 0, 0]⟩,
   ⟨487, [487], 243, [3646338560799, 3666224137454, 3666224137454], [0, 0, 0]⟩,
   ⟨491, [491], 490, [3571255197345, 3608059739623, 3608059739623], [0, 0, 0]⟩,
   ⟨493, [17, 29], 56, [3683406013312, 3688164557688, 3688164557688], [0, 0, 0]⟩,
   ⟨497, [7, 71], 105, [4027636493168, 4043497034238, 4043497034238], [0, 0, 0]⟩,
   ⟨499, [499], 166, [3274216104286, 3391172387260, 3391172387260], [0, 0, 0]⟩,
   ⟨503, [503], 251, [3417677413266, 3436317588688, 3436317588688], [0, 0, 0]⟩,
   ⟨505, [5, 101], 100, [5043967983644, 5042271344290, 5042271344290], [0, 0, 0]⟩,
   ⟨509, [509], 508, [3339225234154, 3347725561338, 3347725561338], [0, 0, 0]⟩,
   ⟨511, [7, 73], 9, [0, 0, 0], [1346816901409, 1339868544601, 1339868544601]⟩,
   ⟨515, [5, 103], 204, [4937698831533, 4932031436238, 4932031436238], [0, 0, 0]⟩,
   ⟨517, [11, 47], 230, [4069037147974, 4097047435411, 4097047435411], [0, 0, 0]⟩,
   ⟨521, [521], 260, [3100299205695, 3087224797345, 3087224797345], [0, 0, 0]⟩,
   ⟨523, [523], 522, [3146780554977, 3179297259334, 3179297259334], [0, 0, 0]⟩,
   ⟨527, [17, 31], 40, [0, 0, 0], [287006896552, 215255172414, 215255172414]⟩,
   ⟨533, [13, 41], 60, [3386800924688, 3464431521252, 3464431521252], [0, 0, 0]⟩,
   ⟨535, [5, 107], 212, [4552336223329, 4582678655601, 4582678655601], [0, 0, 0]⟩,
   ⟨541, [541], 540, [2955202545401, 2962717050463, 2962717050463], [0, 0, 0]⟩,
   ⟨545, [5, 109], 36, [3301847236644, 3547395912123, 3547395912123], [0, 0, 0]⟩,
   ⟨547, [547], 546, [2876195728648, 2905969734880, 2905969734880], [0, 0, 0]⟩,
   ⟨551, [19, 29], 252, [3397227339322, 3394008854982, 3394008854982], [0, 0, 0]⟩,
   ⟨553, [7, 79], 39, [2384644343019, 2369133780384, 2369133780384], [0, 0, 0]⟩,
   ⟨557, [557], 556, [2787571020095, 2794655709939, 2794655709939], [0, 0, 0]⟩,
   ⟨559, [13, 43], 84, [2760408861353, 2774304566268, 2774304566268], [0, 0, 0]⟩,
   ⟨563, [563], 562, [2714743367125, 2742877217515, 2742877217515], [0, 0, 0]⟩,
   ⟨565, [5, 113], 28, [3370325821448, 2960597798965, 2960597798965], [0, 0, 0]⟩,
   ⟨569, [569], 284, [2624871029020, 2592339928393, 2592339928393], [0, 0, 0]⟩,
   ⟨571, [571], 114, [2603666660887, 2613690859390, 2613690859390], [0, 0, 0]⟩,
   ⟨577, [577], 144, [2546476488867, 2454539340482, 2454539340482], [0, 0, 0]⟩,
   ⟨581, [7, 83], 246, [2931591558455, 2963008126302, 2963008126302], [0, 0, 0]⟩,
   ⟨583, [11, 53], 260, [3210910121130, 3212280800814, 3212280800814], [0, 0, 0]⟩,
   ⟨587, [587], 586, [2496910401372, 2522826851578, 2522826851578], [0, 0, 0]⟩,
   ⟨589, [19, 31], 90, [0, 0, 0], [112551724138, 97822252273, 97822252273]⟩,
   ⟨593, [593], 148, [2218587717505, 2180551807104, 2180551807104], [0, 0, 0]⟩,
   ⟨595, [5, 7, 17], 24, [1006179012345, 1041090123456, 1041090123456], [0, 0, 0]⟩,
   ⟨599, [599], 299, [2408683031326, 2421825666030, 2421825666030], [0, 0, 0]⟩,
   ⟨601, [601], 25, [1797251023449, 1801429753760, 1801429753760], [0, 0, 0]⟩,
   ⟨607, [607], 303, [2345523358026, 2358321744817, 2358321744817], [0, 0, 0]⟩,
   ⟨611, [13, 47], 276, [2804151805684, 2824599481184, 2824599481184], [0, 0, 0]⟩,
   ⟨613, [613], 612, [2300779644915, 2306618051875, 2306618051875], [0, 0, 0]⟩,
   ⟨617, [617], 154, [2000633460685, 2081249771114, 2081249771114], [0, 0, 0]⟩,
   ⟨619, [619], 618, [2245005177510, 2268350698358, 2268350698358], [0, 0, 0]⟩,
   ⟨623, [7, 89], 33, [1365713121302, 1348184602670, 1348184602670], [0, 0, 0]⟩,
   ⟨629, [17, 37], 72, [2226296482642, 2239427166118, 2239427166118], [0, 0, 0]⟩,
   ⟨631, [631], 45, [1931172499038, 1938166655083, 1938166655083], [0, 0, 0]⟩,
   ⟨635, [5, 127], 28, [0, 0, 0], [475611428572, 356708571429, 356708571429]⟩,
   ⟨641, [641], 64, [1821960713620, 1844331512869, 1844331512869], [0, 0, 0]⟩,
   ⟨643, [643], 214, [1988680493157, 1990917536018, 1990917536018], [0, 0, 0]⟩,
   ⟨647, [647], 323, [2064114509143, 2075378906361, 2075378906361], [0, 0, 0]⟩,
   ⟨649, [11, 59], 290, [2523096811052, 2519353169169, 2519353169169], [0, 0, 0]⟩,
   ⟨653, [653], 652, [2027141787267, 2032280930951, 2032280930951], [0, 0, 0]⟩,
   ⟨655, [5, 131], 260, [3027008980298, 3046872222522, 3046872222522], [0, 0, 0]⟩,
   ⟨659, [659], 658, [1980332850041, 2000968990397, 2000968990397], [0, 0, 0]⟩,
   ⟨661, [661], 660, [1978298020346, 1983312451950, 1983312451950], [0, 0, 0]⟩,
   ⟨665, [5, 7, 19], 36, [1314954086984, 1998712498991, 1998712498991], [0, 0, 0]⟩,
   ⟨667, [23, 29], 308, [2221105686834, 2225849213285, 2225849213285], [0, 0, 0]⟩,
   ⟨671, [11, 61], 60, [1979332864616, 1863360150659, 1863360150659], [0, 0, 0]⟩,
   ⟨673, [673], 48, [1647824268304, 1659091929656, 1659091929656], [0, 0, 0]⟩,
   ⟨677, [677], 676, [1885761293501, 1890539542623, 1890539542623], [0, 0, 0]⟩,
   ⟨679, [7, 97], 48, [793545723684, 913364035087, 913364035087], [0, 0, 0]⟩,
   ⟨683, [683], 22, [527851240672, 527851240672, 527851240672], [0, 0, 0]⟩,
   ⟨685, [5, 137], 68, [2583999143040, 2613268352337, 2613268352337], [0, 0, 0]⟩,
   ⟨689, [13, 53], 156, [2029530965225, 1943247966469, 1943247966469], [0, 0, 0]⟩,
   ⟨691, [691], 230, [1692369354389, 1743937192255, 1743937192255], [0, 0, 0]⟩,
   ⟨695, [5, 139], 276, [2686315922129, 2703872014782, 2703872014782], [0, 0, 0]⟩,
   ⟨697, [17, 41], 40, [1729085294871, 1529818435897, 1529818435897], [0, 0, 0]⟩,
   ⟨701, [701], 700, [1758671678896, 1763125752951, 1763125752951], [0, 0, 0]⟩,
   ⟨703, [19, 37], 36, [683626863090, 897296330878, 897296330878], [0, 0, 0]⟩,
   ⟨707, [7, 101], 300, [1987456829462, 1982993476493, 1982993476493], [0, 0, 0]⟩,
   ⟨709, [709], 708, [1719153164517, 1723506483970, 1723506483970], [0, 0, 0]⟩,
   ⟨713, [23, 31], 55, [0, 0, 0], [128469323780, 127806538290, 127806538290]⟩,
   ⟨719, [719], 359, [1670978414754, 1680099240388, 1680099240388], [0, 0, 0]⟩,
   ⟨721, [7, 103], 51, [1751449155906, 1752879917830, 1752879917830], [0, 0, 0]⟩,
   ⟨727, [727], 121, [1363433466635, 1362431928405, 1362431928405], [0, 0, 0]⟩,
   ⟨731, [17, 43], 56, [1461148009763, 1436186901079, 1436186901079], [0, 0, 0]⟩,
   ⟨733, [733], 244, [1595594535444, 1549404006021, 1549404006021], [0, 0, 0]⟩,
   ⟨737, [11, 67], 330, [1947735709685, 1945502043733, 1945502043733], [0, 0, 0]⟩,
   ⟨739, [739], 246, [1484677071861, 1514924252852, 1514924252852], [0, 0, 0]⟩,
   ⟨743, [743], 371, [1564652747861, 1573193716797, 1573193716797], [0, 0, 0]⟩,
   ⟨745, [5, 149], 148, [2319147210589, 2318760270625, 2318760270625], [0, 0, 0]⟩,
   ⟨749, [7, 107], 318, [1753907047548, 1773805490575, 1773805490575], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs00_ok : xs00.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs01 : List XRow :=
  [⟨751, [751], 375, [1531458313393, 1539818242736, 1539818242736], [0, 0, 0]⟩,
   ⟨755, [5, 151], 60, [734612895848, 737198130748, 737198130748], [0, 0, 0]⟩,
   ⟨757, [757], 756, [1507782905916, 1511597723783, 1511597723783], [0, 0, 0]⟩,
   ⟨761, [761], 380, [1448213424904, 1443026568364, 1443026568364], [0, 0, 0]⟩,
   ⟨763, [7, 109], 36, [1308537185891, 1365872662305, 1365872662305], [0, 0, 0]⟩,
   ⟨767, [13, 59], 348, [1772399862213, 1790191215446, 1790191215446], [0, 0, 0]⟩,
   ⟨769, [769], 384, [1438309759731, 1417196582615, 1417196582615], [0, 0, 0]⟩,
   ⟨773, [773], 772, [1445933138730, 1449590515063, 1449590515063], [0, 0, 0]⟩,
   ⟨779, [19, 41], 180, [1588831292106, 1597987599823, 1597987599823], [0, 0, 0]⟩,
   ⟨781, [11, 71], 70, [1616277521725, 1660229731846, 1660229731846], [0, 0, 0]⟩,
   ⟨785, [5, 157], 52, [1816994459133, 1875634797695, 1875634797695], [0, 0, 0]⟩,
   ⟨787, [787], 786, [1387823051646, 1402360594854, 1402360594854], [0, 0, 0]⟩,
   ⟨791, [7, 113], 84, [1433249640635, 1449693148977, 1449693148977], [0, 0, 0]⟩,
   ⟨793, [13, 61], 60, [1539414648176, 1509614408491, 1509614408491], [0, 0, 0]⟩,
   ⟨797, [797], 796, [1360057457091, 1363496335373, 1363496335373], [0, 0, 0]⟩,
   ⟨799, [17, 47], 184, [1428957914623, 1429454957884, 1429454957884], [0, 0, 0]⟩,
   ⟨803, [11, 73], 90, [1422886204214, 1428651097548, 1428651097548], [0, 0, 0]⟩,
   ⟨805, [5, 7, 23], 132, [2345105600505, 2348414345354, 2348414345354], [0, 0, 0]⟩,
   ⟨809, [809], 404, [1289801020973, 1278467859388, 1278467859388], [0, 0, 0]⟩,
   ⟨811, [811], 270, [1222881871372, 1274382358292, 1274382358292], [0, 0, 0]⟩,
   ⟨815, [5, 163], 324, [1949496747861, 1962111876506, 1962111876506], [0, 0, 0]⟩,
   ⟨817, [19, 43], 126, [1221408662452, 1235393436897, 1235393436897], [0, 0, 0]⟩,
   ⟨821, [821], 820, [1281611023255, 1284850413278, 1284850413278], [0, 0, 0]⟩,
   ⟨823, [823], 411, [1274969251880, 1281930132156, 1281930132156], [0, 0, 0]⟩,
   ⟨827, [827], 826, [1256656045295, 1269836665144, 1269836665144], [0, 0, 0]⟩,
   ⟨829, [829], 828, [1256965741457, 1260142480485, 1260142480485], [0, 0, 0]⟩,
   ⟨835, [5, 167], 332, [1867211931438, 1865005607321, 1865005607321], [0, 0, 0]⟩,
   ⟨839, [839], 419, [1226756628113, 1233454490090, 1233454490090], [0, 0, 0]⟩,
   ⟨851, [23, 37], 396, [1342986506972, 1345709475434, 1345709475434], [0, 0, 0]⟩,
   ⟨853, [853], 852, [1187149554459, 1190148870599, 1190148870599], [0, 0, 0]⟩,
   ⟨857, [857], 428, [1157896821380, 1140521456081, 1140521456081], [0, 0, 0]⟩,
   ⟨859, [859], 858, [1164662230201, 1176889547546, 1176889547546], [0, 0, 0]⟩,
   ⟨863, [863], 431, [1159408167127, 1165738596938, 1165738596938], [0, 0, 0]⟩,
   ⟨865, [5, 173], 172, [1714429619369, 1714306711962, 1714306711962], [0, 0, 0]⟩,
   ⟨869, [11, 79], 390, [1420705382096, 1430537672781, 1430537672781], [0, 0, 0]⟩,
   ⟨871, [13, 67], 132, [1239254812471, 1216393323514, 1216393323514], [0, 0, 0]⟩,
   ⟨877, [877], 876, [1122992596777, 1125828948344, 1125828948344], [0, 0, 0]⟩,
   ⟨881, [881], 55, [1031274803713, 1033977667562, 1033977667562], [0, 0, 0]⟩,
   ⟨883, [883], 882, [1102138130870, 1113716735470, 1113716735470], [0, 0, 0]⟩,
   ⟨887, [887], 443, [1097457309560, 1103449733156, 1103449733156], [0, 0, 0]⟩,
   ⟨889, [7, 127], 21, [0, 0, 0], [327853714286, 326162285715, 326162285715]⟩,
   ⟨893, [19, 47], 414, [1247294267032, 1252553322631, 1252553322631], [0, 0, 0]⟩,
   ⟨895, [5, 179], 356, [1614851776081, 1625247383903, 1625247383903], [0, 0, 0]⟩,
   ⟨899, [29, 31], 140, [0, 0, 0], [45556650247, 38085542263, 38085542263]⟩,
   ⟨901, [17, 53], 104, [1105665216539, 1062864887800, 1062864887800], [0, 0, 0]⟩,
   ⟨905, [5, 181], 180, [1560530856097, 1559659417164, 1559659417164], [0, 0, 0]⟩,
   ⟨907, [907], 906, [1044516988772, 1055497162814, 1055497162814], [0, 0, 0]⟩,
   ⟨911, [911], 91, [965431853832, 978036331681, 978036331681], [0, 0, 0]⟩,
   ⟨913, [11, 83], 410, [1261139052407, 1260274861206, 1260274861206], [0, 0, 0]⟩,
   ⟨917, [7, 131], 390, [1165917354608, 1179607507654, 1179607507654], [0, 0, 0]⟩,
   ⟨919, [919], 153, [1011551997295, 1017350488447, 1017350488447], [0, 0, 0]⟩,
   ⟨923, [13, 71], 420, [1215129790903, 1224018167313, 1224018167313], [0, 0, 0]⟩,
   ⟨929, [929], 464, [970809255240, 967343168463, 967343168463], [0, 0, 0]⟩,
   ⟨935, [5, 11, 17], 40, [451709629629, 463346666666, 463346666666], [0, 0, 0]⟩,
   ⟨937, [937], 117, [925612513489, 927352790489, 927352790489], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs01_ok : xs01.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs02 : List XRow :=
  [⟨941, [941], 940, [975282809657, 977744255725, 977744255725], [0, 0, 0]⟩,
   ⟨943, [23, 41], 220, [1038232393451, 1043817023697, 1043817023697], [0, 0, 0]⟩,
   ⟨947, [947], 946, [958048778740, 968129834906, 968129834906], [0, 0, 0]⟩,
   ⟨949, [13, 73], 36, [880277907067, 884546959187, 884546959187], [0, 0, 0]⟩,
   ⟨953, [953], 68, [799050409990, 819200573211, 819200573211], [0, 0, 0]⟩,
   ⟨955, [5, 191], 380, [1425717715842, 1424023421390, 1424023421390], [0, 0, 0]⟩,
   ⟨959, [7, 137], 204, [1028732134922, 1014198098882, 1014198098882], [0, 0, 0]⟩,
   ⟨965, [5, 193], 96, [1250164157940, 1158563671041, 1158563671041], [0, 0, 0]⟩,
   ⟨967, [967], 483, [923237153648, 928278908846, 928278908846], [0, 0, 0]⟩,
   ⟨971, [971], 194, [841642190071, 880065481932, 880065481932], [0, 0, 0]⟩,
   ⟨973, [7, 139], 138, [1029218586151, 1027665895752, 1027665895752], [0, 0, 0]⟩,
   ⟨977, [977], 488, [876447702061, 874121832537, 874121832537], [0, 0, 0]⟩,
   ⟨979, [11, 89], 110, [667764260489, 659408862283, 659408862283], [0, 0, 0]⟩,
   ⟨983, [983], 491, [893401738124, 898280672163, 898280672163], [0, 0, 0]⟩,
   ⟨985, [5, 197], 196, [1340386029743, 1336672285202, 1336672285202], [0, 0, 0]⟩,
   ⟨989, [23, 43], 154, [801342849704, 809461018541, 809461018541], [0, 0, 0]⟩,
   ⟨991, [991], 495, [879023474328, 883823939746, 883823939746], [0, 0, 0]⟩,
   ⟨995, [5, 199], 396, [1312945054230, 1311382297591, 1311382297591], [0, 0, 0]⟩,
   ⟨997, [997], 332, [820949480722, 812652437799, 812652437799], [0, 0, 0]⟩,
   ⟨1003, [17, 59], 232, [900617080766, 907726674738, 907726674738], [0, 0, 0]⟩,
   ⟨1007, [19, 53], 468, [984328467912, 983324120412, 983324120412], [0, 0, 0]⟩,
   ⟨1009, [1009], 504, [824278020111, 820145839193, 820145839193], [0, 0, 0]⟩,
   ⟨1013, [1013], 92, [791122643674, 777290761189, 777290761189], [0, 0, 0]⟩,
   ⟨1015, [5, 7, 29], 84, [1423036199162, 1436117251544, 1436117251544], [0, 0, 0]⟩,
   ⟨1019, [1019], 1018, [827315437026, 836034484761, 836034484761], [0, 0, 0]⟩,
   ⟨1021, [1021], 340, [793819062881, 780625236844, 780625236844], [0, 0, 0]⟩,
   ⟨1027, [13, 79], 156, [970954569283, 943401086391, 943401086391], [0, 0, 0]⟩,
   ⟨1031, [1031], 515, [812085250202, 816520386669, 816520386669], [0, 0, 0]⟩,
   ⟨1033, [1033], 258, [732893274938, 759282242190, 759282242190], [0, 0, 0]⟩,
   ⟨1037, [17, 61], 120, [817010168131, 819726671793, 819726671793], [0, 0, 0]⟩,
   ⟨1039, [1039], 519, [799617624649, 803984713349, 803984713349], [0, 0, 0]⟩,
   ⟨1043, [7, 149], 444, [907387317748, 905347835358, 905347835358], [0, 0, 0]⟩,
   ⟨1045, [5, 11, 19], 180, [1509568552139, 1492417523333, 1492417523333], [0, 0, 0]⟩,
   ⟨1049, [1049], 262, [717028938448, 744938274716, 744938274716], [0, 0, 0]⟩,
   ⟨1051, [1051], 350, [736536738894, 740855438731, 740855438731], [0, 0, 0]⟩,
   ⟨1055, [5, 211], 420, [1160289259533, 1167698438640, 1167698438640], [0, 0, 0]⟩,
   ⟨1057, [7, 151], 15, [0, 0, 0], [0, 0, 0]⟩,
   ⟨1061, [1061], 1060, [766966467028, 768899921237, 768899921237], [0, 0, 0]⟩,
   ⟨1063, [1063], 531, [763890167041, 768062251166, 768062251166], [0, 0, 0]⟩,
   ⟨1067, [11, 97], 240, [927235508476, 922717973478, 922717973478], [0, 0, 0]⟩,
   ⟨1069, [1069], 356, [744227346358, 722076173069, 722076173069], [0, 0, 0]⟩,
   ⟨1073, [29, 37], 252, [813406496721, 779050634925, 779050634925], [0, 0, 0]⟩,
   ⟨1079, [13, 83], 492, [886127138508, 895819282314, 895819282314], [0, 0, 0]⟩,
   ⟨1081, [23, 47], 253, [814899264113, 818940492340, 818940492340], [0, 0, 0]⟩,
   ⟨1085, [5, 7, 31], 60, [0, 0, 0], [191337931035, 143503448276, 143503448276]⟩]
set_option maxRecDepth 100000 in
theorem xs02_ok : xs02.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs03 : List XRow :=
  [⟨1087, [1087], 543, [730504779153, 734494634296, 734494634296], [0, 0, 0]⟩,
   ⟨1091, [1091], 1090, [721623902016, 729239390220, 729239390220], [0, 0, 0]⟩,
   ⟨1093, [1093], 364, [678392239598, 673245163938, 673245163938], [0, 0, 0]⟩,
   ⟨1097, [1097], 274, [690519876564, 705719897273, 705719897273], [0, 0, 0]⟩,
   ⟨1099, [7, 157], 156, [783499487941, 788727635054, 788727635054], [0, 0, 0]⟩,
   ⟨1103, [1103], 29, [443942822258, 443556187525, 443556187525], [0, 0, 0]⟩,
   ⟨1105, [5, 13, 17], 24, [162070566778, 162070566778, 162070566778], [0, 0, 0]⟩,
   ⟨1109, [1109], 1108, [701954902472, 703723772752, 703723772752], [0, 0, 0]⟩,
   ⟨1111, [11, 101], 100, [412382573468, 406043761346, 406043761346], [0, 0, 0]⟩,
   ⟨1115, [5, 223], 148, [973679364259, 972347626571, 972347626571], [0, 0, 0]⟩,
   ⟨1117, [1117], 1116, [691927262182, 693670755040, 693670755040], [0, 0, 0]⟩,
   ⟨1121, [19, 59], 522, [764212983240, 773429274768, 773429274768], [0, 0, 0]⟩,
   ⟨1123, [1123], 1122, [681046983113, 688238179901, 688238179901], [0, 0, 0]⟩,
   ⟨1129, [1129], 564, [656875886266, 654475047940, 654475047940], [0, 0, 0]⟩,
   ⟨1133, [11, 103], 510, [831750272704, 837516891096, 837516891096], [0, 0, 0]⟩,
   ⟨1135, [5, 227], 452, [1001846163398, 1008223041637, 1008223041637], [0, 0, 0]⟩,
   ⟨1139, [17, 67], 264, [695633761593, 700995168847, 700995168847], [0, 0, 0]⟩,
   ⟨1141, [7, 163], 162, [749694443331, 751248588557, 751248588557], [0, 0, 0]⟩,
   ⟨1145, [5, 229], 76, [809401609384, 813328768979, 813328768979], [0, 0, 0]⟩,
   ⟨1147, [31, 37], 180, [0, 0, 0], [27333990148, 22980186098, 22980186098]⟩,
   ⟨1151, [1151], 575, [651469095018, 655027515451, 655027515451], [0, 0, 0]⟩,
   ⟨1153, [1153], 288, [639985774302, 623677811091, 623677811091], [0, 0, 0]⟩,
   ⟨1157, [13, 89], 132, [464444525502, 462639883641, 462639883641], [0, 0, 0]⟩,
   ⟨1159, [19, 61], 180, [727729747255, 716945765684, 716945765684], [0, 0, 0]⟩,
   ⟨1163, [1163], 166, [510805976796, 535447976871, 535447976871], [0, 0, 0]⟩,
   ⟨1165, [5, 233], 116, [919679851900, 918912637835, 918912637835], [0, 0, 0]⟩,
   ⟨1169, [7, 167], 249, [719379882677, 722265268839, 722265268839], [0, 0, 0]⟩,
   ⟨1171, [1171], 1170, [626310226556, 632928503693, 632928503693], [0, 0, 0]⟩,
   ⟨1177, [11, 107], 530, [754368706715, 754164956577, 754164956577], [0, 0, 0]⟩,
   ⟨1181, [1181], 236, [608129642310, 585257572461, 585257572461], [0, 0, 0]⟩,
   ⟨1187, [1187], 1186, [609524766500, 615967219230, 615967219230], [0, 0, 0]⟩,
   ⟨1189, [29, 41], 140, [647573805841, 605182124874, 605182124874], [0, 0, 0]⟩,
   ⟨1193, [1193], 298, [558888383594, 579963501595, 579963501595], [0, 0, 0]⟩,
   ⟨1195, [5, 239], 476, [909003699325, 907914901097, 907914901097], [0, 0, 0]⟩,
   ⟨1199, [11, 109], 180, [723755060972, 730133782081, 730133782081], [0, 0, 0]⟩,
   ⟨1201, [1201], 300, [576499558837, 565261585118, 565261585118], [0, 0, 0]⟩,
   ⟨1205, [5, 241], 24, [34442297510, 0, 0], [0, 13100560463, 13100560463]⟩,
   ⟨1207, [17, 71], 280, [619528933929, 619692243691, 619692243691], [0, 0, 0]⟩,
   ⟨1211, [7, 173], 516, [671842216879, 670331526164, 670331526164], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs03_ok : xs03.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs04 : List XRow :=
  [⟨1213, [1213], 1212, [586657576484, 588134804337, 588134804337], [0, 0, 0]⟩,
   ⟨1217, [1217], 152, [563674940476, 523787415696, 523787415696], [0, 0, 0]⟩,
   ⟨1219, [23, 53], 572, [643492231909, 644712055227, 644712055227], [0, 0, 0]⟩,
   ⟨1223, [1223], 611, [576970836756, 580122549785, 580122549785], [0, 0, 0]⟩,
   ⟨1229, [1229], 1228, [571469893826, 572908729326, 572908729326], [0, 0, 0]⟩,
   ⟨1231, [1231], 615, [569490854740, 572601730088, 572601730088], [0, 0, 0]⟩,
   ⟨1235, [5, 13, 19], 36, [333625250324, 230737806533, 230737806533], [0, 0, 0]⟩,
   ⟨1237, [1237], 1236, [564096271741, 565516469895, 565516469895], [0, 0, 0]⟩,
   ⟨1241, [17, 73], 72, [492308035889, 493700348767, 493700348767], [0, 0, 0]⟩,
   ⟨1243, [11, 113], 140, [643383973811, 644638500266, 644638500266], [0, 0, 0]⟩,
   ⟨1247, [29, 43], 28, [186427425790, 139820569342, 139820569342], [0, 0, 0]⟩,
   ⟨1249, [1249], 156, [400805797363, 434698655927, 434698655927], [0, 0, 0]⟩,
   ⟨1253, [7, 179], 534, [621792993523, 629387975714, 629387975714], [0, 0, 0]⟩,
   ⟨1255, [5, 251], 100, [808253301984, 797579055687, 797579055687], [0, 0, 0]⟩,
   ⟨1259, [1259], 1258, [541748100526, 547479941244, 547479941244], [0, 0, 0]⟩,
   ⟨1261, [13, 97], 48, [0, 0, 0], [190460476476, 133528674907, 133528674907]⟩,
   ⟨1265, [5, 11, 23], 220, [1041365511578, 1028778016290, 1028778016290], [0, 0, 0]⟩,
   ⟨1267, [7, 181], 180, [604027374337, 607301012754, 607301012754], [0, 0, 0]⟩,
   ⟨1271, [31, 41], 20, [0, 0, 0], [220774535810, 165580901857, 165580901857]⟩,
   ⟨1273, [19, 67], 198, [600586477721, 601561620609, 601561620609], [0, 0, 0]⟩,
   ⟨1277, [1277], 1276, [529284546934, 530616775287, 530616775287], [0, 0, 0]⟩,
   ⟨1279, [1279], 639, [527520452052, 530402177855, 530402177855], [0, 0, 0]⟩,
   ⟨1283, [1283], 1282, [521653344497, 527174288389, 527174288389], [0, 0, 0]⟩,
   ⟨1285, [5, 257], 16, [0, 0, 0], [1291513481, 968635111, 968635111]⟩,
   ⟨1289, [1289], 161, [474525354905, 474789354172, 474789354172], [0, 0, 0]⟩,
   ⟨1291, [1291], 1290, [515203043883, 520656270045, 520656270045], [0, 0, 0]⟩,
   ⟨1295, [5, 7, 37], 36, [577732549480, 697081690508, 697081690508], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs04_ok : xs04.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs05 : List XRow :=
  [⟨1297, [1297], 648, [500133432450, 496286969457, 496286969457], [0, 0, 0]⟩,
   ⟨1301, [1301], 1300, [509922391340, 511205705241, 511205705241], [0, 0, 0]⟩,
   ⟨1303, [1303], 651, [508254163082, 511030694310, 511030694310], [0, 0, 0]⟩,
   ⟨1307, [1307], 1306, [502656245771, 507977721137, 507977721137], [0, 0, 0]⟩,
   ⟨1309, [7, 11, 17], 120, [684488173296, 683614232967, 683614232967], [0, 0, 0]⟩,
   ⟨1313, [13, 101], 300, [567195583144, 533453342801, 533453342801], [0, 0, 0]⟩,
   ⟨1315, [5, 263], 524, [750206303303, 749305156357, 749305156357], [0, 0, 0]⟩,
   ⟨1319, [1319], 659, [495990459249, 498700028672, 498700028672], [0, 0, 0]⟩,
   ⟨1321, [1321], 60, [417301408137, 416526260859, 416526260859], [0, 0, 0]⟩,
   ⟨1327, [1327], 221, [480319293821, 482779131948, 482779131948], [0, 0, 0]⟩,
   ⟨1333, [31, 43], 70, [0, 0, 0], [60001441788, 45001081341, 45001081341]⟩,
   ⟨1337, [7, 191], 285, [549326396133, 551533372197, 551533372197], [0, 0, 0]⟩,
   ⟨1339, [13, 103], 204, [567022187529, 570672716562, 570672716562], [0, 0, 0]⟩,
   ⟨1343, [17, 79], 312, [499322026647, 499445492622, 499445492622], [0, 0, 0]⟩,
   ⟨1345, [5, 269], 268, [706783484072, 706294500568, 706294500568], [0, 0, 0]⟩,
   ⟨1349, [19, 71], 630, [540501651150, 542833074615, 542833074615], [0, 0, 0]⟩,
   ⟨1351, [7, 193], 96, [477660263052, 476173751999, 476173751999], [0, 0, 0]⟩,
   ⟨1355, [5, 271], 540, [706438525477, 705589245883, 705589245883], [0, 0, 0]⟩,
   ⟨1357, [23, 59], 638, [515325592247, 519112704011, 519112704011], [0, 0, 0]⟩,
   ⟨1361, [1361], 680, [451816725909, 450104375077, 450104375077], [0, 0, 0]⟩,
   ⟨1363, [29, 47], 644, [515355063146, 516754166108, 516754166108], [0, 0, 0]⟩,
   ⟨1367, [1367], 683, [461749314910, 464271915513, 464271915513], [0, 0, 0]⟩,
   ⟨1373, [1373], 1372, [457807804090, 458959512950, 458959512950], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs05_ok : xs05.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs06 : List XRow :=
  [⟨1379, [7, 197], 588, [517391058705, 516227236042, 516227236042], [0, 0, 0]⟩,
   ⟨1381, [1381], 1380, [452515341296, 453653689414, 453653689414], [0, 0, 0]⟩,
   ⟨1385, [5, 277], 92, [618301997043, 629351441484, 629351441484], [0, 0, 0]⟩,
   ⟨1387, [19, 73], 18, [0, 0, 0], [0, 0, 0]⟩,
   ⟨1391, [13, 107], 636, [530115546250, 536176269279, 536176269279], [0, 0, 0]⟩,
   ⟨1393, [7, 199], 99, [482338645851, 484077072546, 484077072546], [0, 0, 0]⟩,
   ⟨1397, [11, 127], 70, [0, 0, 0], [63414857143, 55720228572, 55720228572]⟩,
   ⟨1399, [1399], 233, [390595515738, 390929307066, 390929307066], [0, 0, 0]⟩,
   ⟨1403, [23, 61], 660, [483313670274, 484209106526, 484209106526], [0, 0, 0]⟩,
   ⟨1405, [5, 281], 140, [647273643851, 647864883666, 647864883666], [0, 0, 0]⟩,
   ⟨1409, [1409], 704, [425527819794, 420774397118, 420774397118], [0, 0, 0]⟩,
   ⟨1411, [17, 83], 328, [450773581003, 454127074903, 454127074903], [0, 0, 0]⟩,
   ⟨1415, [5, 283], 188, [596869651685, 616788687772, 616788687772], [0, 0, 0]⟩,
   ⟨1417, [13, 109], 36, [305692142830, 351321199832, 351321199832], [0, 0, 0]⟩,
   ⟨1423, [1423], 237, [405655583174, 407209688526, 407209688526], [0, 0, 0]⟩,
   ⟨1427, [1427], 1426, [421614609561, 426084108992, 426084108992], [0, 0, 0]⟩,
   ⟨1429, [1429], 84, [346077165607, 304303065571, 304303065571], [0, 0, 0]⟩,
   ⟨1433, [1433], 179, [416786518424, 419105215200, 419105215200], [0, 0, 0]⟩,
   ⟨1435, [5, 7, 41], 60, [556431209032, 605737455312, 605737455312], [0, 0, 0]⟩,
   ⟨1439, [1439], 719, [416672381469, 418948830594, 418948830594], [0, 0, 0]⟩,
   ⟨1441, [11, 131], 130, [473282386859, 470971491607, 470971491607], [0, 0, 0]⟩,
   ⟨1447, [1447], 723, [412075133040, 414326476969, 414326476969], [0, 0, 0]⟩,
   ⟨1451, [1451], 1450, [407772755680, 412096562163, 412096562163], [0, 0, 0]⟩,
   ⟨1453, [1453], 1452, [408750980584, 409778877952, 409778877952], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs06_ok : xs06.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs07 : List XRow :=
  [⟨1457, [31, 47], 115, [0, 0, 0], [28672863569, 28524937532, 28524937532]⟩,
   ⟨1459, [1459], 486, [373884000438, 389730540338, 389730540338], [0, 0, 0]⟩,
   ⟨1463, [7, 11, 19], 90, [249698188762, 360257891820, 360257891820], [0, 0, 0]⟩,
   ⟨1465, [5, 293], 292, [597805422616, 597484661955, 597484661955], [0, 0, 0]⟩,
   ⟨1469, [13, 113], 84, [401623384887, 414771027185, 414771027185], [0, 0, 0]⟩,
   ⟨1471, [1471], 245, [395546408857, 397801836706, 397801836706], [0, 0, 0]⟩,
   ⟨1477, [7, 211], 210, [444009918510, 443397806759, 443397806759], [0, 0, 0]⟩,
   ⟨1481, [1481], 370, [337581176547, 355725570470, 355725570470], [0, 0, 0]⟩,
   ⟨1483, [1483], 1482, [390352686482, 394493061141, 394493061141], [0, 0, 0]⟩,
   ⟨1487, [1487], 743, [390191518065, 392323354723, 392323354723], [0, 0, 0]⟩,
   ⟨1489, [1489], 744, [381438692337, 376797637654, 376797637654], [0, 0, 0]⟩,
   ⟨1493, [1493], 1492, [387128087862, 388101435708, 388101435708], [0, 0, 0]⟩,
   ⟨1495, [5, 13, 23], 132, [645567262934, 603300249944, 603300249944], [0, 0, 0]⟩,
   ⟨1499, [1499], 1498, [382058308047, 386111313263, 386111313263], [0, 0, 0]⟩,
   ⟨1501, [19, 79], 234, [433101136936, 435964823696, 435964823696], [0, 0, 0]⟩,
   ⟨1505, [5, 7, 43], 84, [583272989946, 573411811206, 573411811206], [0, 0, 0]⟩,
   ⟨1507, [11, 137], 340, [456062580612, 455124837893, 455124837893], [0, 0, 0]⟩,
   ⟨1511, [1511], 755, [377887873756, 379952517782, 379952517782], [0, 0, 0]⟩,
   ⟨1513, [17, 89], 88, [217272912958, 220367394229, 220367394229], [0, 0, 0]⟩,
   ⟨1517, [37, 41], 180, [395638955577, 382051779496, 382051779496], [0, 0, 0]⟩,
   ⟨1523, [1523], 1522, [370103783197, 374030829535, 374030829535], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs07_ok : xs07.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs08 : List XRow :=
  [⟨1529, [11, 139], 690, [444932403374, 444953735637, 444953735637], [0, 0, 0]⟩,
   ⟨1531, [1531], 1530, [366243412876, 370129775490, 370129775490], [0, 0, 0]⟩,
   ⟨1535, [5, 307], 204, [533030167290, 531624328711, 531624328711], [0, 0, 0]⟩,
   ⟨1537, [29, 53], 364, [397137246972, 380491000623, 380491000623], [0, 0, 0]⟩,
   ⟨1541, [23, 67], 66, [209180282833, 208504736769, 208504736769], [0, 0, 0]⟩,
   ⟨1543, [1543], 771, [362368059459, 364347944663, 364347944663], [0, 0, 0]⟩,
   ⟨1547, [7, 13, 17], 24, [31242255892, 23431691919, 23431691919], [0, 0, 0]⟩,
   ⟨1549, [1549], 1548, [359625762342, 360529749563, 360529749563], [0, 0, 0]⟩,
   ⟨1553, [1553], 194, [263588019700, 287980698504, 287980698504], [0, 0, 0]⟩,
   ⟨1555, [5, 311], 620, [535989897707, 535343268177, 535343268177], [0, 0, 0]⟩,
   ⟨1559, [1559], 779, [354964258994, 356903708785, 356903708785], [0, 0, 0]⟩,
   ⟨1561, [7, 223], 111, [372422485056, 374339904464, 374339904464], [0, 0, 0]⟩,
   ⟨1565, [5, 313], 156, [518515587857, 520526342118, 520526342118], [0, 0, 0]⟩,
   ⟨1567, [1567], 783, [351347161118, 353266856151, 353266856151], [0, 0, 0]⟩,
   ⟨1571, [1571], 1570, [347818497739, 351510622624, 351510622624], [0, 0, 0]⟩,
   ⟨1577, [19, 83], 738, [382049745911, 386977034589, 386977034589], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs08_ok : xs08.all exRow = true := by decide +kernel
end Goldbach.Lk4T
end

section
namespace Goldbach.Lk4T
set_option maxRecDepth 100000 in
def xs09 : List XRow :=
  [⟨1579, [1579], 526, [319231691531, 331639965198, 331639965198], [0, 0, 0]⟩,
   ⟨1583, [1583], 791, [344276876968, 346157957315, 346157957315], [0, 0, 0]⟩,
   ⟨1585, [5, 317], 316, [514948820500, 513881437394, 513881437394], [0, 0, 0]⟩,
   ⟨1589, [7, 227], 678, [385685298438, 390501197778, 390501197778], [0, 0, 0]⟩,
   ⟨1591, [37, 43], 252, [305312116816, 306737180683, 306737180683], [0, 0, 0]⟩,
   ⟨1595, [5, 11, 29], 140, [634135753294, 618960387447, 618960387447], [0, 0, 0]⟩,
   ⟨1597, [1597], 532, [326730664777, 319473210335, 319473210335], [0, 0, 0]⟩,
   ⟨1601, [1601], 400, [318962181275, 307250873442, 307250873442], [0, 0, 0]⟩,
   ⟨1603, [7, 229], 228, [335327568803, 333826428392, 333826428392], [0, 0, 0]⟩,
   ⟨1607, [1607], 803, [334064996425, 335890303234, 335890303234], [0, 0, 0]⟩,
   ⟨1609, [1609], 201, [330664253656, 332413977732, 332413977732], [0, 0, 0]⟩,
   ⟨1613, [1613], 52, [283219038449, 272619240193, 272619240193], [0, 0, 0]⟩,
   ⟨1615, [5, 17, 19], 72, [141596869200, 145019527152, 145019527152], [0, 0, 0]⟩,
   ⟨1619, [1619], 1618, [327487061815, 330964730799, 330964730799], [0, 0, 0]⟩,
   ⟨1621, [1621], 1620, [328369740307, 329194930198, 329194930198], [0, 0, 0]⟩,
   ⟨1627, [1627], 542, [300243952369, 313675928877, 313675928877], [0, 0, 0]⟩,
   ⟨1631, [7, 233], 87, [350304295277, 352039442797, 352039442797], [0, 0, 0]⟩,
   ⟨1633, [23, 71], 385, [353190924632, 354963049951, 354963049951], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs09_ok : xs09.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs10 : List XRow :=
  [⟨1637, [1637], 1636, [321978338337, 322787419386, 322787419386], [0, 0, 0]⟩,
   ⟨1639, [11, 149], 740, [396307881736, 396685148157, 396685148157], [0, 0, 0]⟩,
   ⟨1643, [31, 53], 260, [0, 0, 0], [12986737401, 10984120888, 10984120888]⟩,
   ⟨1645, [5, 7, 47], 276, [547600342275, 548174854671, 548174854671], [0, 0, 0]⟩,
   ⟨1649, [17, 97], 48, [220197960830, 162778237694, 162778237694], [0, 0, 0]⟩,
   ⟨1651, [13, 127], 84, [0, 0, 0], [43237402598, 34923636364, 34923636364]⟩,
   ⟨1655, [5, 331], 60, [309370570102, 287950455276, 287950455276], [0, 0, 0]⟩,
   ⟨1657, [1657], 92, [281522000613, 232754063601, 232754063601], [0, 0, 0]⟩,
   ⟨1661, [11, 151], 30, [13869562018, 14325049631, 14325049631], [0, 0, 0]⟩,
   ⟨1663, [1663], 831, [311934040551, 313638472584, 313638472584], [0, 0, 0]⟩,
   ⟨1667, [1667], 1666, [308887572258, 312168941034, 312168941034], [0, 0, 0]⟩,
   ⟨1669, [1669], 1668, [309742889304, 310521136172, 310521136172], [0, 0, 0]⟩,
   ⟨1673, [7, 239], 357, [350273581061, 351684094817, 351684094817], [0, 0, 0]⟩,
   ⟨1679, [23, 73], 99, [285396013756, 285645145540, 285645145540], [0, 0, 0]⟩,
   ⟨1685, [5, 337], 84, [286656952407, 288113794256, 288113794256], [0, 0, 0]⟩,
   ⟨1687, [7, 241], 24, [5995321943, 5995321943, 5995321943], [0, 0, 0]⟩,
   ⟨1691, [19, 89], 198, [204823010119, 202819075558, 202819075558], [0, 0, 0]⟩,
   ⟨1693, [1693], 1692, [301018269100, 301774532537, 301774532537], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs10_ok : xs10.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs11 : List XRow :=
  [⟨1697, [1697], 848, [293727395927, 290018740373, 290018740373], [0, 0, 0]⟩,
   ⟨1699, [1699], 566, [278240208386, 283613999213, 283613999213], [0, 0, 0]⟩,
   ⟨1703, [13, 131], 780, [352381676814, 356520812983, 356520812983], [0, 0, 0]⟩,
   ⟨1705, [5, 11, 31], 20, [0, 0, 0], [318896551725, 239172413794, 239172413794]⟩,
   ⟨1709, [1709], 244, [263830323619, 237560102407, 237560102407], [0, 0, 0]⟩,
   ⟨1711, [29, 59], 812, [325440415753, 327203854808, 327203854808], [0, 0, 0]⟩,
   ⟨1717, [17, 101], 200, [302420665625, 286198865589, 286198865589], [0, 0, 0]⟩,
   ⟨1721, [1721], 215, [287834433856, 289359090253, 289359090253], [0, 0, 0]⟩,
   ⟨1723, [1723], 574, [269585170035, 276421093095, 276421093095], [0, 0, 0]⟩,
   ⟨1727, [11, 157], 260, [344872035209, 346117064561, 346117064561], [0, 0, 0]⟩,
   ⟨1729, [7, 13, 19], 36, [0, 0, 0], [148363636364, 111272727273, 111272727273]⟩,
   ⟨1733, [1733], 1732, [287275117637, 287996757983, 287996757983], [0, 0, 0]⟩,
   ⟨1735, [5, 347], 692, [427491859656, 430172763646, 430172763646], [0, 0, 0]⟩,
   ⟨1739, [37, 47], 828, [311607687905, 312416685410, 312416685410], [0, 0, 0]⟩,
   ⟨1741, [1741], 1740, [284639607445, 285354608941, 285354608941], [0, 0, 0]⟩,
   ⟨1745, [5, 349], 348, [419967808960, 419579645440, 419579645440], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs11_ok : xs11.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs12 : List XRow :=
  [⟨1747, [1747], 1746, [281229445463, 284218702014, 284218702014], [0, 0, 0]⟩,
   ⟨1751, [17, 103], 408, [292405334801, 292467868519, 292467868519], [0, 0, 0]⟩,
   ⟨1753, [1753], 146, [236041543460, 250933264237, 250933264237], [0, 0, 0]⟩,
   ⟨1757, [7, 251], 150, [305345909623, 300650490861, 300650490861], [0, 0, 0]⟩,
   ⟨1759, [1759], 879, [278799108026, 280322554192, 280322554192], [0, 0, 0]⟩,
   ⟨1763, [41, 43], 140, [243250289729, 243600164492, 243600164492], [0, 0, 0]⟩,
   ⟨1765, [5, 353], 88, [368123854164, 361365201602, 361365201602], [0, 0, 0]⟩,
   ⟨1769, [29, 61], 420, [282773966814, 271555854897, 271555854897], [0, 0, 0]⟩,
   ⟨1771, [7, 11, 23], 330, [401004494501, 401807915187, 401807915187], [0, 0, 0]⟩,
   ⟨1777, [1777], 74, [226660098164, 217776018019, 217776018019], [0, 0, 0]⟩,
   ⟨1781, [13, 137], 204, [304092994612, 299947729246, 299947729246], [0, 0, 0]⟩,
   ⟨1783, [1783], 891, [271340566137, 272823271457, 272823271457], [0, 0, 0]⟩,
   ⟨1787, [1787], 1786, [268773111770, 271630726948, 271630726948], [0, 0, 0]⟩,
   ⟨1789, [1789], 596, [248569975853, 248161785360, 248161785360], [0, 0, 0]⟩,
   ⟨1793, [11, 163], 810, [322816423457, 322881152534, 322881152534], [0, 0, 0]⟩,
   ⟨1795, [5, 359], 716, [401960914071, 401474445973, 401474445973], [0, 0, 0]⟩,
   ⟨1799, [7, 257], 48, [126763225081, 130596825072, 130596825072], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs12_ok : xs12.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs13 : List XRow :=
  [⟨1801, [1801], 25, [0, 0, 0], [95677153975, 95183546415, 95183546415]⟩,
   ⟨1807, [13, 139], 276, [311925212588, 313857734739, 313857734739], [0, 0, 0]⟩,
   ⟨1811, [1811], 362, [235925484073, 251706034933, 251706034933], [0, 0, 0]⟩,
   ⟨1817, [23, 79], 429, [284644054358, 286075482630, 286075482630], [0, 0, 0]⟩,
   ⟨1819, [17, 107], 424, [269836271274, 271775242272, 271775242272], [0, 0, 0]⟩,
   ⟨1823, [1823], 911, [259558344922, 260976690862, 260976690862], [0, 0, 0]⟩,
   ⟨1829, [31, 59], 290, [0, 0, 0], [10417673197, 8968736985, 8968736985]⟩,
   ⟨1831, [1831], 305, [235502712689, 235968660095, 235968660095], [0, 0, 0]⟩,
   ⟨1835, [5, 367], 732, [384589579801, 384123928103, 384123928103], [0, 0, 0]⟩,
   ⟨1837, [11, 167], 830, [314451625756, 316636619567, 316636619567], [0, 0, 0]⟩,
   ⟨1841, [7, 263], 393, [289093707432, 290258828719, 290258828719], [0, 0, 0]⟩,
   ⟨1843, [19, 97], 144, [279631830386, 273057863203, 273057863203], [0, 0, 0]⟩,
   ⟨1847, [1847], 923, [252853682751, 254235404337, 254235404337], [0, 0, 0]⟩,
   ⟨1853, [17, 109], 72, [204194245734, 169480493538, 169480493538], [0, 0, 0]⟩,
   ⟨1855, [5, 7, 53], 156, [415123033834, 417796425225, 417796425225], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs13_ok : xs13.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs14 : List XRow :=
  [⟨1861, [1861], 1860, [249097016101, 249722511287, 249722511287], [0, 0, 0]⟩,
   ⟨1865, [5, 373], 372, [368871025090, 368557939808, 368557939808], [0, 0, 0]⟩,
   ⟨1867, [1867], 1866, [246220630290, 248839768857, 248839768857], [0, 0, 0]⟩,
   ⟨1871, [1871], 935, [246405487153, 247751984849, 247751984849], [0, 0, 0]⟩,
   ⟨1873, [1873], 936, [240619440273, 237941387564, 237941387564], [0, 0, 0]⟩,
   ⟨1877, [1877], 1876, [244866186727, 245481030731, 245481030731], [0, 0, 0]⟩,
   ⟨1879, [1879], 939, [244310825145, 245645880443, 245645880443], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs14_ok : xs14.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs15 : List XRow :=
  [⟨1883, [7, 269], 804, [276743004556, 276119975762, 276119975762], [0, 0, 0]⟩,
   ⟨1885, [5, 13, 29], 84, [364747630677, 335024884008, 335024884008], [0, 0, 0]⟩,
   ⟨1889, [1889], 472, [231282610703, 223031865784, 223031865784], [0, 0, 0]⟩,
   ⟨1891, [31, 61], 60, [0, 0, 0], [48645236704, 36483927528, 36483927528]⟩,
   ⟨1895, [5, 379], 756, [358184477172, 360425346320, 360425346320], [0, 0, 0]⟩,
   ⟨1897, [7, 271], 135, [267286686122, 268257109456, 268257109456], [0, 0, 0]⟩,
   ⟨1901, [1901], 1900, [238719222202, 239318592390, 239318592390], [0, 0, 0]⟩,
   ⟨1903, [11, 173], 860, [293425727125, 293718547414, 293718547414], [0, 0, 0]⟩,
   ⟨1907, [1907], 1906, [235994266336, 238505208480, 238505208480], [0, 0, 0]⟩,
   ⟨1909, [23, 83], 902, [257625801934, 259804527770, 259804527770], [0, 0, 0]⟩,
   ⟨1913, [1913], 239, [222024810889, 222377328324, 222377328324], [0, 0, 0]⟩,
   ⟨1915, [5, 383], 764, [353062260062, 352634424719, 352634424719], [0, 0, 0]⟩,
   ⟨1919, [19, 101], 900, [266161699613, 265870465055, 265870465055], [0, 0, 0]⟩,
   ⟨1921, [17, 113], 56, [146445190817, 81522282851, 81522282851], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs15_ok : xs15.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs16 : List XRow :=
  [⟨1927, [41, 47], 460, [241152149550, 242432925687, 242432925687], [0, 0, 0]⟩,
   ⟨1931, [1931], 1930, [230161326392, 232610538017, 232610538017], [0, 0, 0]⟩,
   ⟨1933, [1933], 644, [222855033484, 217817196714, 217817196714], [0, 0, 0]⟩,
   ⟨1937, [13, 149], 444, [252059247002, 238384411378, 238384411378], [0, 0, 0]⟩,
   ⟨1939, [7, 277], 276, [253953683241, 245852747446, 245852747446], [0, 0, 0]⟩,
   ⟨1943, [29, 67], 924, [251243870008, 252748266128, 252748266128], [0, 0, 0]⟩,
   ⟨1945, [5, 389], 388, [338361339970, 338085757797, 338085757797], [0, 0, 0]⟩,
   ⟨1949, [1949], 1948, [227099873824, 227669998674, 227669998674], [0, 0, 0]⟩,
   ⟨1951, [1951], 975, [226603826368, 227842152505, 227842152505], [0, 0, 0]⟩,
   ⟨1955, [5, 17, 23], 88, [93764009635, 96030964902, 96030964902], [0, 0, 0]⟩,
   ⟨1957, [19, 103], 306, [249523621465, 254103466846, 254103466846], [0, 0, 0]⟩,
   ⟨1961, [37, 53], 468, [232686410554, 224597705405, 224597705405], [0, 0, 0]⟩,
   ⟨1963, [13, 151], 60, [0, 0, 0], [4204189547, 3153142160, 3153142160]⟩,
   ⟨1967, [7, 281], 210, [240438172859, 246606608724, 246606608724], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs16_ok : xs16.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs17 : List XRow :=
  [⟨1969, [11, 179], 890, [267369706749, 267444160206, 267444160206], [0, 0, 0]⟩,
   ⟨1973, [1973], 1972, [221605776007, 222162074409, 222162074409], [0, 0, 0]⟩,
   ⟨1979, [1979], 1978, [219125977465, 221458366245, 221458366245], [0, 0, 0]⟩,
   ⟨1981, [7, 283], 282, [226686950816, 239652972789, 239652972789], [0, 0, 0]⟩,
   ⟨1985, [5, 397], 44, [110333526709, 89416827549, 89416827549], [0, 0, 0]⟩,
   ⟨1987, [1987], 1986, [217364124854, 219677857972, 219677857972], [0, 0, 0]⟩,
   ⟨1991, [11, 181], 180, [181878882477, 167512386703, 167512386703], [0, 0, 0]⟩,
   ⟨1993, [1993], 996, [210534209031, 209708019467, 209708019467], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs17_ok : xs17.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xs18 : List XRow :=
  [⟨1997, [1997], 1996, [216308666396, 216851635283, 216851635283], [0, 0, 0]⟩,
   ⟨1999, [1999], 333, [214663674910, 215838985919, 215838985919], [0, 0, 0]⟩]
set_option maxRecDepth 100000 in
theorem xs18_ok : xs18.all exRow = true := by decide +kernel
set_option maxRecDepth 100000 in
def xsAll : List XRow := xs00 ++ xs01 ++ xs02 ++ xs03 ++ xs04 ++ xs05 ++ xs06 ++ xs07 ++ xs08 ++ xs09 ++ xs10 ++ xs11 ++ xs12 ++ xs13 ++ xs14 ++ xs15 ++ xs16 ++ xs17 ++ xs18
set_option maxRecDepth 100000 in
theorem total_ok : totalOK xsAll jzP jzN = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ret_ok : retOK jRows xsAll = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sorted_ok : sortedLt (xsAll.map XRow.d) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem len_ok : xsAll.length = 594 := by decide +kernel
set_option maxRecDepth 100000 in
theorem jsorted_ok : sortedLt (jRows.map JRow.d) = true := by decide +kernel
end Goldbach.Lk4T
end
