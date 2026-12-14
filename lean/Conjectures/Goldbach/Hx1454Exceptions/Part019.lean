import Conjectures.Goldbach.Hx1454Exceptions.Part015
import Conjectures.Goldbach.Hx1454Exceptions.Part017
import Conjectures.Goldbach.Hx1454Exceptions.Part018
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.GroupAbsorb -/
section
namespace HXEX19.Collision

private theorem group_off_diagonal {N v D Z R C : ℝ} (hn : 0 < N)
    (h : (N*v)^2 ≤ C*N*(N*diagonal D Z + 2*R))
    (hd : 16384*D^2 ≤ Z ∨ 2*C ≤ v^2) :
    N*v^2 ≤ 4*C*R := by
  apply le_of_mul_le_mul_left _ hn
  unfold diagonal at h
  split at h
  · linarith only [h, sq_nonneg (N*v)]
  next h' =>
    linarith only [h, mul_le_mul_of_nonneg_left (hd.resolve_left h') (sq_nonneg N)]

private theorem group_dense {x δ H Z v A : ℝ} (hx : 1 ≤ x) (hd : 0 < δ)
    (hh : 0 < H) (hz : 0 < Z) (ha : A^2*(2^160)^2 ≤ x^(δ/2))
    (hbig : Z*H^2 ≤ 2^163*x^(11/8:ℝ)) (hv : x^(11/16+δ/2) ≤ 2*v) :
    2*(524288*A^2*Z*H^2) ≤ v^2 := by
  have hx' := zero_lt_one.trans_le hx
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  calc
    _ = 8*524288*A^2*(Z*H^2) := by ring
    _ ≤ 2^22*A^2*(2^163*x^(11/8:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
        (mul_pos hz (pow_pos hh 2)).le (by positivity)
    _ = A^2*(2^22*2^163)*x^(11/8:ℝ) := by
      rw [mul_comm (2^22:ℝ), ← mul_assoc, mul_assoc (A^2)]
    _ ≤ A^2*(2^160)^2*x^(11/8:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
    _ ≤ x^(δ/2)*x^(11/8:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ (x^(11/16+δ/2))^2 := by
      rw [← Real.rpow_add hx', ← Real.rpow_mul_natCast hx'.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith
    _ ≤ (2*v)^2 := pow_le_pow_left₀ (by positivity) hv 2
    _ = _ := by ring

theorem group_absorb_at_height {x N v e R F T H Z δ : ℝ} {L : ℕ}
    (hx : 1 ≤ x) (hd : 0 < δ) (hn : 0 < N) (hv : 0 < v)
    (hh : 0 < H) (hz : 0 < Z) (he : N*v ≤ F*e) (hp : 0 ≤ F*T)
    (hb : e^2 ≤ 524288*Z*T^2*N*(H*L)^2*(N*diagonal (H*L) Z + 2*R))
    (hr : Z*(H*L)^2*R*v^2 ≤ 2^270*x^(27/8+δ/2))
    (hs : 16384*(H*L)^2 ≤ Z ∨ L = 1)
    (hbig : (Z*H^2 ≤ 2^163*x^(11/8:ℝ) ∧ x^(11/16+δ/2) ≤ 2*v) ∨
      2*(524288*(F*T)^2*Z*H^2) ≤ v^2)
    (hf : F*T*2^160 ≤ x^(δ/4)) :
    N*v^4 ≤ x*x^(19/8+δ) := by
  have hx' := zero_lt_one.trans_le hx
  have ha : (F*T)^2*(2^160)^2 ≤ x^(δ/2) := by
    have h := pow_le_pow_left₀ (mul_nonneg hp (by positivity)) hf 2
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le] at h
    convert h using 2
    push_cast
    ring
  let C := 524288*(F*T)^2*Z*(H*L)^2
  have hpair : (N*v)^2 ≤ C*N*(N*diagonal (H*L) Z + 2*R) := by
    apply (pow_le_pow_left₀ (mul_pos hn hv).le he 2).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hb (sq_nonneg F)).trans_eq
    unfold C
    ring
  have hdiag : 16384*(H*L)^2 ≤ Z ∨ 2*C ≤ v^2 := by
    rcases hs with h | rfl
    · exact Or.inl h
    · right
      simp only [C, Nat.cast_one, mul_one]
      exact hbig.elim (fun h => group_dense hx hd hh hz ha h.1 h.2) id
  have hc := group_off_diagonal hn hpair hdiag
  calc
    _ = N*v^2*v^2 := by ring
    _ ≤ 4*C*R*v^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (4*524288)*(F*T)^2*(Z*(H*L)^2*R*v^2) := by unfold C; ring
    _ ≤ (4*524288)*(F*T)^2*(2^270*x^(27/8+δ/2)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (F*T)^2*(4*524288*2^270)*x^(27/8+δ/2) := by
      rw [mul_comm (4*524288:ℝ), ← mul_assoc, mul_assoc ((F*T)^2)]
    _ ≤ (F*T)^2*(2^160)^2*x^(27/8+δ/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [show 270 = 135+135 from rfl, pow_add]
      norm_num
    _ ≤ x^(δ/2)*x^(27/8+δ/2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx', mul_comm x, ← Real.rpow_add_one hx'.ne']
      congr 1
      ring

theorem group_absorb {x N v e R F T H Z δ : ℝ} {L : ℕ}
    (hx : 1 ≤ x) (hd : 0 < δ) (hn : 0 < N) (hv : 0 < v)
    (hh : 0 < H) (hz : 0 < Z) (he : N*v ≤ F*e) (hp : 0 ≤ F*T)
    (hb : e^2 ≤ 524288*Z*T^2*N*(H*L)^2*(N*diagonal (H*L) Z + 2*R))
    (hr : Z*(H*L)^2*R*v^2 ≤ 2^270*x^(27/8+δ/2))
    (hs : 16384*(H*L)^2 ≤ Z ∨ L = 1)
    (hbig : Z*H^2 ≤ 2^163*x^(11/8:ℝ))
    (hv' : x^(11/16+δ/2) ≤ 2*v)
    (hf : F*T*2^160 ≤ x^(δ/4)) :
    N*v^4 ≤ x*x^(19/8+δ) := by
  exact group_absorb_at_height hx hd hn hv hh hz he hp hb hr hs (Or.inl ⟨hbig,hv'⟩) hf

end HXEX19.Collision
end

/- Goldbach19.GroupTest -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P B : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

set_option maxRecDepth 4096 in
theorem group_test (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hd : 0 < δ) (hb : ProductBlock ψ X δ t J V P j s)
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*X, |side s E k| ≤ B)
    (hf : loss (4*X)*(B^2*((depth (4*X):ℝ)+1))*2^160 ≤ (X:ℝ)^(δ/4))
    (A : Finset (Part j)) (ha : (length s:ℝ) ≤ (mass s A:ℝ)^4)
    (hu : (mass s A:ℝ) ≤ 2*(X:ℝ)^(3/8:ℝ)) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hv := hb.block.2.1
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.critical.2.1
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have ht := hb.block.2.2.2 k hk
  have hv' : (X:ℝ)^(11/16+δ/2) ≤ 2*V := (ht.1.trans ht.2.2.1.2).le
  have hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V :=
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (11/16:ℝ) ≤ 11/16+δ/2)).trans hv'
  have hh := zero_lt_one.trans_le (height_ge s A)
  have hz : 1 ≤ (groupEnd X s A:ℝ) := by exact_mod_cast (group_limits A hb.upper).1
  have hz' := zero_lt_one.trans_le hz
  obtain ⟨h1,h2,h3⟩ := group_sizes hx A hb.upper ha hu
  obtain ⟨L,hl,hs,hr⟩ := group_scale hh hz hx' h2
  have hrow := group_row hx hv hh hz' hl hd h1 h2 hp hr
  have he := group_bound hψ hm hx hb A hc hl
  have hbig := hb.large
  unfold Large at hbig
  have hf' := loss_pos (4*X)
  exact group_absorb hx' hd hn hv hh hz' hbig (by positivity) he hrow hs h3 hv' hf

set_option maxRecDepth 4096 in
private theorem group_budget {d C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      loss (4*X)*((C*(↑(4*X:ℕ):ℝ)^(d/16))^2*((depth (4*X):ℝ)+1))*2^160 ≤
        (X:ℝ)^d := by
  obtain ⟨N,hN⟩ := flat_budget hd (pow_pos hC 2) (by positivity : (0:ℝ) < 2^161)
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hy : 0 < 4*X := by omega
  have hy' : 0 < (↑(4*X:ℕ):ℝ) := by positivity
  have hh := depth_ge (4*X)
  have hl : 1 ≤ logCost (4*X) := by
    have h : 1 ≤ (↑(4*X:ℕ):ℝ) := by exact_mod_cast hy
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*↑(4*X:ℕ)))
  have h := loss_pos (4*X)
  have hh' : (depth (4*X):ℝ)+1 ≤ 2*logCost (4*X)*(depth (4*X):ℝ) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (depth (4*X):ℝ))]
  rw [mul_pow,← Real.rpow_mul_natCast hy'.le,
    show d/16*(↑(2:ℕ):ℝ)=d/8 by push_cast; ring]
  refine le_trans ?_ (hN X (by omega))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ C^2 * (↑(4*X:ℕ):ℝ)^(d/8))) h.le)
      (by positivity : (0:ℝ) ≤ 2^160)).trans_eq
  ring

theorem group_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s → ∀ A : Finset (Part j),
        (length s:ℝ) ≤ (mass s A:ℝ)^4 → (mass s A:ℝ) ≤ 2*(X:ℝ)^(3/8:ℝ) →
        (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨C,hC,hc⟩ := side_bound (show 0 < δ/4/16 by positivity)
  obtain ⟨N,hN⟩ := group_budget hd' hC
  refine ⟨max 1 N,?_⟩
  intro X hX t J V P j s hb A ha hu
  have hc' (E : Finset (Part j)) := hc (4*X) j s E hb.order
  exact group_test hψ hm (by omega) hd hb hc' (hN X (by omega)) A ha hu

end HXEX19.Boxes
end

/- Goldbach19.WidthGap -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

noncomputable def threshold (X : ℕ) : ℝ := (4*(X:ℝ))^(1/8:ℝ)

theorem threshold_bounds (hx : 0 < X) :
    1 ≤ threshold X ∧ (threshold X)^8 = 4*(X:ℝ) ∧
      (X:ℝ)^(1/8:ℝ) ≤ threshold X ∧
      (threshold X)^3 ≤ 2*(X:ℝ)^(3/8:ℝ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hp : 0 ≤ 4*(X:ℝ) := by positivity
  unfold threshold
  refine ⟨Real.one_le_rpow (by linarith) (by norm_num),?_,
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num),?_⟩
  · rw [← Real.rpow_mul_natCast hp,show (1/8:ℝ)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  rw [← Real.rpow_mul_natCast hp,show (1/8:ℝ)*(↑(3:ℕ):ℝ) = 3/8 by norm_num,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by norm_num : (3/8:ℝ) ≤ 1/2)).trans
  rw [← Real.sqrt_eq_rpow]
  norm_num

theorem atom_widths (hx : 0 < X) (hb : NarrowBlock ψ X δ t J V P j s) :
    (∀ i : Part j, (width s i:ℝ) ≤ (threshold X)^3) ∧
    (∀ i : Fin j, (width s (.inl i):ℝ) ≤ threshold X) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  obtain ⟨ht,_,hs,_⟩ := threshold_bounds hx
  have hshort (i : Fin j) : (width s (.inl i):ℝ) ≤ threshold X :=
    (hb.short i).trans ((Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (1/24:ℝ) ≤ 1/8)).trans hs)
  refine ⟨?_,hshort⟩
  rintro (i|i)
  · exact (hshort i).trans (le_self_pow₀ ht (by decide))
  apply (hb.narrow i).le.trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hs 3)
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (X:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)

theorem real_mass {Y : ℕ} (s : Shape Y j) (A : Finset (Part j)) :
    (∏ i ∈ A, (width s i:ℝ)) = (mass s A:ℝ) := by
  rw [← Nat.cast_prod]
  rfl

def WidthGap (s : Shape (4*X) j) : Prop :=
  ∀ A : Finset (Part j), (mass s A:ℝ) ≤ (threshold X)^3 →
    (mass s A:ℝ)^4 < (length s:ℝ)

theorem gap_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s →
      (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) ∨ WidthGap s := by
  obtain ⟨N,hN⟩ := group_eventually hψ hm hd
  refine ⟨max 1 N,?_⟩
  intro X hX t J V P j s hb
  by_cases h : WidthGap s
  · exact .inr h
  unfold WidthGap at h
  push Not at h
  obtain ⟨A,h1,h2⟩ := h
  exact .inl (hN X (by omega) t J V P j s hb A h2
    (h1.trans (threshold_bounds (show 0 < X by omega)).2.2.2))

end HXEX19.Boxes
end

/- Goldbach19.FiveAtoms -/
section
open Finset

namespace HXEX19.Collision

private theorem prod_pairs {α : Type} [DecidableEq α] (x : α → ℝ)
    (hx : ∀ a, 1 ≤ x a) {B : ℝ} (hb : 1 ≤ B) (P : Finset α)
    (hp : ∀ a ∈ P, ∀ c ∈ P, a ≠ c → B < x a * x c)
    (n : ℕ) (hn : 2 * n ≤ P.card) (hpos : 0 < n) : B^n < ∏ a ∈ P, x a := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, ha, c, hc, hac⟩ := one_lt_card.mp (show 1 < P.card by omega)
    have hc' : c ∈ P.erase a := mem_erase.mpr ⟨hac.symm, hc⟩
    let Q := (P.erase a).erase c
    have hQ : Q ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
    have hcard : 2 * n ≤ Q.card := by
      unfold Q
      rw [card_erase_of_mem hc', card_erase_of_mem ha]
      omega
    have h1 : 1 ≤ ∏ b ∈ Q, x b := one_le_prod₀ fun b _ => hx b
    have hrest : B^n ≤ ∏ b ∈ Q, x b := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simpa only [pow_zero] using h1
      · exact (ih Q (fun b hb d hd => hp b (hQ hb) d (hQ hd)) hcard h).le
    rw [pow_succ', ← mul_prod_erase _ x ha, ← mul_prod_erase _ x hc', ← mul_assoc]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hp a ha c hc hac) hrest
      (zero_le_one.trans hb) (zero_lt_one.trans_le h1)

theorem five_atoms {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {M T : ℝ} (hw : ∀ i, 1 ≤ w i) (hm : 1 < M) (ht : 1 ≤ T)
    (hp : ∏ i, w i = M) (hmT : M ≤ T^8) (ha : ∀ i, w i ≤ T^3)
    (hgap : ∀ A : Finset ι, (∏ i ∈ A, w i) ≤ T^3 → (∏ i ∈ A, w i)^4 < M) :
    let A := univ.filter fun i => T < w i
    let R := ∏ i ∈ Aᶜ, w i
    A.card = 5 ∧ (∀ i ∈ A, (w i * R)^4 < M) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → T^3 < w i * w j) := by
  intro A R
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  have h8 : M ≤ (T^2)^4 := by rw [← pow_mul]; exact hmT
  have hR : 1 ≤ R := one_le_prod₀ fun i _ => hw i
  have htotal : (∏ i ∈ A, w i) * R = M := (prod_mul_prod_compl A w).trans hp
  
  have habsorb (S : Finset ι) (hs : S ⊆ A) (hS : ∏ i ∈ S, w i ≤ T^3) :
      ((∏ i ∈ S, w i) * R)^4 < M := by
    have hd : Disjoint Aᶜ S :=
      disjoint_left.mpr fun _ hi hi' => (mem_compl.mp hi) (hs hi')
    have step (B : Finset ι) (hb : B ⊆ Aᶜ) : (∏ i ∈ B ∪ S, w i)^4 < M := by
      induction B using Finset.induction_on with
      | empty => simpa only [empty_union] using hgap S hS
      | @insert j B hj ih =>
        have hjA := mem_compl.mp (hb (mem_insert_self j B))
        have hjT : w j ≤ T :=
          le_of_not_gt fun h => hjA (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hjS : j ∉ B ∪ S := fun h => (mem_union.mp h).elim hj (fun h' => hjA (hs h'))
        have hprev : (∏ i ∈ B ∪ S, w i) ≤ T^2 :=
          le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (sq_nonneg T)
            ((ih ((subset_insert j B).trans hb)).le.trans h8)
        apply hgap
        rw [insert_union, prod_insert hjS, pow_succ']
        exact mul_le_mul hjT hprev (prod_nonneg fun i _ => zero_le_one.trans (hw i)) ht0
    have h := step Aᶜ (Subset.refl _)
    rw [prod_union hd, mul_comm] at h
    exact h
  have hsmall (i : ι) (hi : i ∈ A) : (w i * R)^4 < M := by
    simpa only [prod_singleton] using
      habsorb {i} (singleton_subset_iff.mpr hi) (by simpa using ha i)
  have hpair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T^3 < w i * w j := by
    intro i hi j hj hij
    by_contra! hle
    have hprod : (∏ k ∈ ({i, j} : Finset ι), w k) = w i * w j := by
      rw [prod_insert (by simp [hij]), prod_singleton]
    have hlt := hgap {i, j} (hprod.trans_le hle)
    rw [hprod] at hlt
    have hlow : T^2 ≤ w i * w j := by
      rw [sq]
      exact mul_le_mul (mem_filter.mp hi).2.le (mem_filter.mp hj).2.le ht0
        (zero_le_one.trans (hw i))
    exact hlt.not_ge (h8.trans (pow_le_pow_left₀ (sq_nonneg T) hlow 4))
  refine ⟨?_, hsmall, hpair⟩
  have hne : A.Nonempty := by
    by_contra! hempty
    have h := habsorb ∅ (empty_subset _) (by rw [prod_empty]; exact one_le_pow₀ ht)
    rw [hempty, prod_empty, one_mul] at htotal
    rw [prod_empty, one_mul, htotal] at h
    exact h.not_ge (le_self_pow₀ hm.le (by decide))
  have hlo : 4 < A.card := by
    by_contra! hle
    have hlt : (∏ i ∈ A, (w i * R)^4) < ∏ _i ∈ A, M :=
      prod_lt_prod_of_nonempty₀
        (fun i _ => pow_pos (mul_pos (zero_lt_one.trans_le (hw i)) (zero_lt_one.trans_le hR)) _)
        hsmall hne
    rw [prod_pow, prod_mul_distrib, prod_const, prod_const] at hlt
    have hM : M ≤ (∏ i ∈ A, w i) * R^A.card := by
      rw [← htotal]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR (card_pos.mpr hne).ne')
        (prod_nonneg fun i _ => zero_le_one.trans (hw i))
    exact hlt.not_ge ((pow_le_pow_right₀ hm.le hle).trans
      (pow_le_pow_left₀ (zero_le_one.trans hm.le) hM 4))
  have hhi : A.card < 6 := by
    by_contra! hle
    have hlt := prod_pairs w hw (one_le_pow₀ ht) A hpair 3 hle (by decide)
    rw [← pow_mul] at hlt
    have hupper : (∏ i ∈ A, w i) ≤ M := by
      rw [← htotal]
      exact le_mul_of_one_le_right (prod_nonneg fun i _ => zero_le_one.trans (hw i)) hR
    exact hlt.not_ge ((hupper.trans hmT).trans (pow_le_pow_right₀ ht (by decide)))
  omega

end HXEX19.Collision
end

/- Goldbach19.FiveBlock -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

noncomputable def bigAtoms (s : Shape (4*X) j) : Finset (Part j) :=
  univ.filter fun i => threshold X < (width s i:ℝ)

noncomputable def residueMass (s : Shape (4*X) j) : ℕ := mass s (bigAtoms s)ᶜ

structure FiveBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  narrow : NarrowBlock ψ X δ t J V P j s
  gap : WidthGap s
  order : 5 ≤ j
  number : (bigAtoms s).card = 5
  flat : ∀ i ∈ bigAtoms s, ∃ a : FlatIndex j, i = .inr a
  small : ∀ i ∈ bigAtoms s, ((width s i:ℝ) * residueMass s)^4 < (length s:ℝ)
  pair : ∀ i ∈ bigAtoms s, ∀ k ∈ bigAtoms s, i ≠ k →
    (threshold X)^3 < (width s i:ℝ) * width s k

theorem length_gt_one (hx : 0 < X) (hd : 0 < δ) (hb : ProductBlock ψ X δ t J V P j s) :
    1 < (length s:ℝ) :=
  lt_of_le_of_lt (Real.one_le_rpow (by exact_mod_cast hx) (by positivity)) hb.long

set_option maxRecDepth 4096 in
theorem five_of_gap (hx : 0 < X) (hd : 0 < δ) (hb : NarrowBlock ψ X δ t J V P j s)
    (hg : WidthGap s) : FiveBlock ψ X δ t J V P j s := by
  let w (i : Part j) := (width s i:ℝ)
  obtain ⟨hT,hpow,_,_⟩ := threshold_bounds hx
  obtain ⟨ha,hs⟩ := atom_widths hx hb
  have he : ∏ i, w i = (length s:ℝ) := real_mass s univ
  have hw (i) : 1 ≤ w i := by unfold w; exact_mod_cast width_pos s i
  have hu : (length s:ℝ) ≤ (threshold X)^8 := by
    rw [hpow]
    exact_mod_cast hb.flat.product.upper.le
  have hgap (A : Finset (Part j)) : (∏ i ∈ A, w i) ≤ (threshold X)^3 →
      (∏ i ∈ A, w i)^4 < (length s:ℝ) := by
    unfold w
    rw [real_mass]
    exact hg A
  obtain ⟨h5,hsmall,hpair⟩ := five_atoms w hw (length_gt_one hx hd hb.flat.product)
    hT he hu ha hgap
  have hflat (i) (hi : i ∈ bigAtoms s) : ∃ a : FlatIndex j, i = .inr a := by
    rcases i with i|i
    · exact False.elim ((hs i).not_gt (mem_filter.mp hi).2)
    exact ⟨i,rfl⟩
  have hN : (bigAtoms s).card = 5 := h5
  have hj : 5 ≤ j := by
    have hsub : bigAtoms s ⊆ (univ : Finset (FlatIndex j)).image (Sum.inr : FlatIndex j → Part j) := by
      intro i hi
      obtain ⟨a,rfl⟩ := hflat i hi
      exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
    have h := (card_le_card hsub).trans card_image_le
    rw [hN,card_univ] at h
    simp only [FlatIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at h
    omega
  refine ⟨hb,hg,hj,hN,hflat,?_,hpair⟩
  intro i hi
  unfold residueMass
  rw [← real_mass]
  exact hsmall i hi

end HXEX19.Boxes
end
