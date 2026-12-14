import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Kernel

/-!
Centered residue indicators are their own Gram kernel. Multiplying a form
by one such kernel is a sum of the same form on weighted inputs.
The two weights may differ by separate permutations of the residue classes.
-/

noncomputable section
namespace PrimeMid

open Finset

variable {A : Finset ℕ} {H D : Ker} {p r s : ℕ}

private def crossGram (J : Finset ℕ) (u v : ℕ → ℕ → ℝ) : Ker :=
  fun a b => ∑ j ∈ J, u a j * v b j

private theorem B_crossGram (A J : Finset ℕ) (H u v : Ker) (f g : ℕ → ℝ) :
    B A (H * crossGram J u v) f g =
      ∑ j ∈ J, B A H (fun a => f a * u a j) (fun b => g b * v b j) := by
  simp only [B, Pi.mul_apply, crossGram, mul_sum]
  rw [sum_comm (s := J)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := J)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

private theorem Pos.mul_crossGram (h : Pos A D) (J : Finset ℕ) (u : Ker) :
    Pos A (D * PrimeMid.crossGram J u u) := by
  intro f
  rw [B_crossGram]
  exact sum_nonneg fun _ _ => h _

private theorem Dom.mul_crossGram (h : Dom A H D) (J : Finset ℕ) (u v : Ker)
    (huv : crossGram J u u = crossGram J v v) :
    Dom A (H * crossGram J u v) (D * crossGram J u u) := by
  intro f g
  have e : B A (D * crossGram J u u) g g = B A (D * crossGram J v v) g g := by rw [huv]
  rw [e, B_crossGram, B_crossGram, B_crossGram, ← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun _ _ => h _ _

theorem C_gram (hp : 0 < p) (a b : ℕ) :
    (∑ j ∈ range p, C p a j * C p b j) = C p a b := by
  let u : Ker := fun n j => if n % p = j then 1 else 0
  have hu (n : ℕ) : ∑ j ∈ range p, u n j = 1 := by
    simp [u, Nat.mod_lt n hp]
  have huv : ∑ j ∈ range p, u a j * u b j = if a % p = b % p then 1 else 0 := by
    simp [u, Nat.mod_lt b hp, eq_comm]
  have hC (n j : ℕ) (hj : j ∈ range p) : C p n j = u n j - 1 / (p : ℝ) := by
    rw [C, Nat.mod_eq_of_lt (mem_range.mp hj)]
  calc
    _ = ∑ j ∈ range p, (u a j - 1 / (p : ℝ)) * (u b j - 1 / (p : ℝ)) :=
      sum_congr rfl fun j hj => by rw [hC a j hj, hC b j hj]
    _ = C p a b := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, huv, hu,
        sum_const, card_range, nsmul_eq_mul, C]
      have hpos : (0 : ℝ) < p := by exact_mod_cast hp
      field_simp
      ring

theorem C_unit (hr : r.Coprime p) (a b : ℕ) :
    C p (r*a) (r*b) = C p a b := by
  have eq : (r*a) % p = (r*b) % p ↔ a % p = b % p := by
    change Nat.ModEq p (r*a) (r*b) ↔ Nat.ModEq p a b
    exact ⟨Nat.ModEq.cancel_left_of_coprime hr.symm, fun h => h.mul_left r⟩
  simp only [C, eq]

private theorem crossGram_C (hp : 0 < p) (hr : r.Coprime p) :
    crossGram (range p) (fun a => C p (r*a)) (fun a => C p (r*a)) = C p := by
  funext a b
  exact (C_gram hp (r*a) (r*b)).trans (C_unit hr a b)

theorem Dom.mul_C (h : Dom A H D) (hp : 0 < p) (hr : r.Coprime p) (hs : s.Coprime p) :
    Dom A (fun a b => H a b * C p (r*a) (s*b)) (D * C p) := by
  have e : crossGram (range p) (fun a => C p (r*a)) (fun b => C p (s*b)) =
      (fun a b => C p (r*a) (s*b)) := by
    funext a b
    exact C_gram hp (r*a) (s*b)
  have hd := h.mul_crossGram (range p) (fun a => C p (r*a)) (fun b => C p (s*b))
    ((crossGram_C hp hr).trans (crossGram_C hp hs).symm)
  rw [e, crossGram_C hp hr] at hd
  exact hd

theorem Pos.mul_C (h : Pos A D) (hp : 0 < p) : Pos A (D * C p) := by
  have e : crossGram (range p) (C p) (C p) = C p := by
    funext a b
    exact C_gram hp a b
  rw [← e]
  exact h.mul_crossGram (range p) (C p)

private theorem crossGram_K (hp : p.Prime) (h3 : ¬p ≤ 3) :
    let u := fun a j => C p a j - C p (2*a) j
    crossGram (range p) u u = K p := by
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  intro u
  funext a b
  simp only [crossGram, u, sub_mul, mul_sub, sum_sub_distrib, C_gram hp.pos, C_unit hcop]
  rw [K, ite_eq_right h3]
  unfold C
  simp only [eq_comm (a := (2*a) % p) (b := b % p)]
  ring

theorem Pos.mul_K (h : Pos A D) (hp : p.Prime) : Pos A (D * K p) := by
  by_cases h3 : p ≤ 3
  · have he : D * K p = (1 / ((p : ℝ) - 1)) • D := by
      funext a b
      simp [K, h3, mul_comm]
    have hgt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [he]
    exact h.smul (div_nonneg zero_le_one (sub_nonneg.mpr hgt.le))
  · rw [← crossGram_K hp h3]
    exact h.mul_crossGram _ _

theorem Pos.kp_C (A : Finset ℕ) (l : ℕ) : Pos A (kp C l) := by
  suffices h : ∀ t : Finset ℕ, (∀ p ∈ t, 0 < p) →
      Pos A (fun a b => ∏ p ∈ t, C p a b) from
    h l.primeFactors fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp only [prod_empty]
    exact Pos.one
  | @insert p t hp ih =>
    intro ht
    have h := (ih fun q hq => ht q (mem_insert_of_mem hq)).mul_C (ht p (mem_insert_self _ _))
    exact h.congr fun a _ b _ => by rw [prod_insert hp, mul_comm]; rfl

end PrimeMid
