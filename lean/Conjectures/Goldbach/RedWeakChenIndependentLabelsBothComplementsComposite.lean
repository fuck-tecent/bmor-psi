import Mathlib

open Finset Filter
open scoped Topology

private noncomputable def bankTheta (a t : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 t).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 3]), Real.log p

private theorem scaled (a h : ℕ) (ha : a.Coprime 3) (hh : 0 < h) :
    Tendsto (fun n : ℕ => bankTheta a (h*n)/(n:ℝ)) atTop (𝓝 ((h:ℝ)/2)) := by
  have hx : Tendsto (fun n : ℕ => (h:ℝ)*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by exact_mod_cast hh) tendsto_natCast_atTop_atTop
  have hw := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp hx
  have hw' := hw.mul_const (h:ℝ)
  convert hw' using 1
  · ext n
    simp only [Function.comp_apply, bankTheta, ← Nat.cast_mul, Nat.floor_natCast]
    push_cast
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  · rw [show Nat.totient 3 = 2 by decide]; push_cast; ring
private theorem windows (a h : ℕ) (ha : a.Coprime 3) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, h*n < p ∧ p ≤ (h+1)*n ∧ p.Prime ∧ p ≡ a [MOD 3] := by
  have hm := (scaled a h ha hh).eventually_lt (scaled a (h+1) ha (by omega))
    (by push_cast; linarith)
  filter_upwards [hm] with n hn
  by_contra! hnone
  have sets : ((Ioc 0 (h*n)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 3])) =
    ((Ioc 0 ((h+1)*n)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 3])) := by
    ext p
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      exact ⟨⟨h₁,h₂.trans (Nat.mul_le_mul_right n (by omega))⟩,hp⟩
    · rintro ⟨⟨h₁,h₂⟩,hp,ha'⟩
      exact ⟨⟨h₁,by by_contra! h; exact hnone p h h₂ hp ha'⟩,hp,ha'⟩
  simp only [bankTheta,sets,lt_self_iff_false] at hn


theorem Conjectures.Goldbach.RedWeakChenIndependentLabelsBothComplementsComposite : (∀ J B : ℕ, ∃ X : ℕ, B < X ∧ X % 6 = 2 ∧ ∃ S : Finset ℕ, S.card = J ∧
  (∀ m ∈ S, X < 2*m ∧ 4*m ≤ 3*X ∧
    (∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ q ≤ 2*r ∧ m=r*q ∧ q^2 < r^5) ∧
    3 < m-2 ∧ 3 ∣ m-2 ∧ 3 < X-m ∧ 3 ∣ X-m) ∧
  (∀ m ∈ S, ∀ n ∈ S, m ≠ n → Nat.Coprime m n)) := by
  classical
  intro J B
  let H := J+1
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i : Fin J,
      (∃ p : ℕ, (20*H+i.val)*n < p ∧ p ≤ (20*H+i.val+1)*n ∧ p.Prime ∧ p ≡ 1 [MOD 3]) ∧
      (∃ p : ℕ, (22*H+i.val)*n < p ∧ p ≤ (22*H+i.val+1)*n ∧ p.Prime ∧ p ≡ 2 [MOD 3]) := by
    rw [Filter.eventually_all]
    intro i
    exact (windows 1 _ (by decide) (by dsimp [H]; omega)).and
      (windows 2 _ (by decide) (by dsimp [H]; omega))
  obtain ⟨n,hn,hw⟩ := (hall.and (eventually_ge_atTop (B+4))).exists
  choose r hr using (fun i => (hn i).1)
  choose q hq using (fun i => (hn i).2)
  let t := H*n
  have ht : B+4 ≤ t := by
    dsimp [t]; exact hw.trans (Nat.le_mul_of_pos_left n (by dsimp [H];omega))
  have fr (i : Fin J) : 20*t < r i ∧ 21*t ≥ r i := by
    obtain ⟨hl,hu,_⟩ := hr i
    have hl' := Nat.mul_le_mul_right n (Nat.le_add_right (20*H) i.val)
    have hb := Nat.mul_le_mul_right n (show 20*H+i.val+1 ≤ 21*H by dsimp [H]; omega)
    exact ⟨by simpa only [t,Nat.mul_assoc] using hl'.trans_lt hl,
      by simpa only [t,Nat.mul_assoc] using hu.trans hb⟩
  have fq (i : Fin J) : 22*t < q i ∧ 23*t ≥ q i := by
    obtain ⟨hl,hu,_⟩ := hq i
    have hl' := Nat.mul_le_mul_right n (Nat.le_add_right (22*H) i.val)
    have hb := Nat.mul_le_mul_right n (show 22*H+i.val+1 ≤ 23*H by dsimp [H]; omega)
    exact ⟨by simpa only [t,Nat.mul_assoc] using hl'.trans_lt hl,
      by simpa only [t,Nat.mul_assoc] using hu.trans hb⟩
  have mono (b : ℕ) (f : Fin J → ℕ)
      (hf : ∀ i : Fin J, (b+i.val)*n < f i ∧ f i ≤ (b+i.val+1)*n) : StrictMono f := by
    intro i j hij
    have hle := Nat.mul_le_mul_right n (show b+i.val+1 ≤ b+j.val by have hh : i.val < j.val := hij; omega)
    exact lt_of_le_of_lt ((hf i).2.trans (by simpa [Nat.add_assoc] using hle)) (hf j).1
  have mr := mono (20*H) r (fun i => ⟨(hr i).1,(hr i).2.1⟩)
  have mq := mono (22*H) q (fun i => ⟨(hq i).1,(hq i).2.1⟩)
  let f := fun i : Fin J => r i * q i
  have mf : StrictMono f := fun i j h => (Nat.mul_lt_mul_of_pos_right (mr h) (hq i).2.2.1.pos).trans_le (Nat.mul_le_mul_left _ (mq h).le)
  let X := 720*t^2+2
  refine ⟨X, by dsimp [X]; nlinarith [le_self_pow (by omega : 1 ≤ t) (by decide : 2 ≠ 0)],
    by dsimp [X]; omega,univ.image f,?_,?_,?_⟩
  · simp [card_image_of_injective _ mf.injective]
  · intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have low := Nat.mul_le_mul (fr i).1.le (fq i).1.le
    have high := Nat.mul_le_mul (fr i).2 (fq i).2
    have hl : 440*t^2 ≤ f i := by dsimp [f]; nlinarith
    have hu : f i ≤ 483*t^2 := by dsimp [f]; nlinarith
    have ht2 : 4 ≤ t^2 := by nlinarith
    have hmod : f i % 3 = 2 := by
      dsimp [f];rw [Nat.mul_mod,show r i % 3 = 1 from (hr i).2.2.2,show q i % 3 = 2 from (hq i).2.2.2]
    have hq2 : q i ≤ 2*r i := by have := (fr i).1; have := (fq i).2; omega
    refine ⟨by dsimp [X];omega, by dsimp [X];omega,
      ⟨r i,q i,(hr i).2.2.1,(hq i).2.2.1,by have := (fr i).2; have := (fq i).1; omega,hq2,rfl,?_⟩,
      by omega,by omega,by dsimp [X];omega,by dsimp [X];omega⟩
    have h := Nat.pow_le_pow_left hq2 2
    have hr3 : 3 ≤ r i := by have := (fr i).1; omega
    have hc : 4 < r i ^ 3 := by
      have H3 := Nat.pow_le_pow_left hr3 3
      norm_num at H3
      omega
    calc
      _ ≤ (2*r i)^2 := h
      _ = 4 * r i^2 := by ring
      _ < r i^3 * r i^2 := Nat.mul_lt_mul_of_pos_right hc (pow_pos (hr i).2.2.1.pos _)
      _ = _ := by ring
  · intro m hm l hl hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    have hij : i ≠ j := fun h => hne (congrArg f h)
    have sep (u v : Fin J) : r u < q v := by have := (fr u).2; have := (fq v).1; omega
    exact (((Nat.coprime_primes (hr i).2.2.1 (hr j).2.2.1).mpr (mr.injective.ne hij)).mul_right
      ((Nat.coprime_primes (hr i).2.2.1 (hq j).2.2.1).mpr (sep i j).ne)).mul_left
      (((Nat.coprime_primes (hq i).2.2.1 (hr j).2.2.1).mpr (sep j i).ne').mul_right
      ((Nat.coprime_primes (hq i).2.2.1 (hq j).2.2.1).mpr (mq.injective.ne hij)))

