import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof001
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Elementary
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseClosure

/- Transfer05 -/
namespace Chowla05
open Chowla02 Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

structure Data (n d e : ℕ) where
  Mn : Finset R3
  Md : Finset R3
  Me : Finset R3
  hMn : Box Mn n
  hMd : Box Md d
  hMe : Box Me e
  mu : R3 → ℤ
  hmu : IsMobius3 mu
  lam : ZMod 3
  h : R3
  hl : lam = 1 ∨ lam = -1
  hh : h ≠ 0
  hs : ∀ f ∈ Mn, C lam * f + h ∈ Mn
  J : R3 → ℂ
  hc : Indicator h J
  ψ : R3 → ℂ
  hp : Character ψ

variable {n d e : ℕ}

noncomputable def Data.val (A : Data n d e) :=
  bilinear n A.Mn A.Md A.Me A.mu A.lam A.h A.J A.ψ

theorem Data.shift_degree (A : Data n d e) : A.h.natDegree ≤ n := by
  have ht := (A.hMn _).mp (A.hs (X^n) ((A.hMn _).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩))
  have hb := natDegree_sub_le (C A.lam * X^n + A.h) (C A.lam * X^n)
  rw [add_sub_cancel_left,ht.2] at hb
  exact hb.trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le))

theorem Data.sum_bound (A : Data n d e) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ D ∈ A.Md, ∀ M ∈ A.Me, IsCoprime D M → IsCoprime (D*M) A.h →
      ‖fiber n A.Mn A.mu A.lam A.h A.J A.ψ D M‖ ≤ ((3:ℝ)^(d+e))⁻¹ * B) :
    ‖A.val‖ ≤ B := by
  rw [Data.val, expand]
  calc
    _ ≤ ∑ _D ∈ A.Md, ∑ _M ∈ A.Me, ((3:ℝ)^(d+e))⁻¹ * B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun D hd => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun M he => ?_)
      by_cases h : IsCoprime D M ∧ IsCoprime (D*M) A.h
      · exact hf D hd M he h.1 h.2
      rw [fiber_zero A.hl A.hc ((A.hMd D).mp hd).1 ((A.hMe M).mp he).1 h, norm_zero]
      positivity
    _ = B := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, monicBoxCard A.hMd,
        monicBoxCard A.hMe, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, ← pow_add, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem Data.transfer (A : Data n d e) (hde : d + e ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ (MA : Finset R3), Box MA (n-d-e) → ∀ (D M a b : R3),
      D.Monic → D.natDegree = d → M.Monic → M.natDegree = e →
      IsCoprime D M → IsCoprime (D*M) A.h → M*b = C A.lam * D*a + A.h →
      (∀ x ∈ MA, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
       (C A.lam*D*x+b).Monic ∧ (C A.lam*D*x+b).natDegree = n-e) →
      ∀ χ : R3 → ℂ, χ 0 = 1 → (∀ u v, χ (u+v) = χ u * χ v) → (∀ u, ‖χ u‖ = 1) →
        ‖((3:ℂ)^(n-d-e))⁻¹ * ∑ x ∈ MA, χ (x-X^(n-d-e)) * (A.mu (M*x+a):ℂ) *
          (A.mu (C A.lam * D*x+b):ℂ)‖ ≤ B) :
    ‖A.val‖ ≤ (2:ℝ)^(normalizedFactors A.h).toFinset.card * B := by
  obtain ⟨MA,hMA⟩ := affine05_box (n-d-e)
  refine A.sum_bound (by positivity) ?_
  intro D hd M he hDM hcop
  obtain ⟨hD,h₁⟩ := (A.hMd D).mp hd
  obtain ⟨hM,h₂⟩ := (A.hMe M).mp he
  obtain ⟨a,b,f₀,hab,hrows,heq⟩ := affine05_sum hde A.hMn hMA hD h₁ hM h₂ hDM A.hl
    A.hs A.mu A.J A.ψ A.hp.2.1
  rw [fiber, heq, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_mul, A.hp.2.2, one_mul]
  exact mul_le_mul_of_nonneg_left (copInd_affine_bound MA D M a b A.lam (n-d-e) A.mu
    A.hh A.J A.hc A.ψ A.hp.1 A.hp.2.1 A.hp.2.2
    (hf MA hMA D M a b hD h₁ hM h₂ hDM hcop hab hrows)) (by positivity)

end Chowla05

/- CopMain05 -/
namespace Chowla05
open Chowla02 Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {n d e N : ℕ} {a b F G u v : R3}

def copScreen (a F : R3) : ℂ := if IsCoprime F a then 1 else 0

theorem copScreen_spec (a : R3) : Indicator a (copScreen a) :=
  fun _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

def copBox (d : ℕ) : Finset R3 := Classical.choose (affine05_box d)

theorem copBox_spec (d : ℕ) : Box (copBox d) d := Classical.choose_spec (affine05_box d)

/-- The residual degree after removing the fixed component is nonnegative. -/
def copFixed (a : R3) (d : ℕ) : Finset R3 :=
  (monicDivisors05 a).filter fun U => U.natDegree ≤ d

def copSigned (mu : R3 → ℤ) (Sd : Finset R3) (F : R3) : ℂ :=
  ∑ D ∈ Sd.filter (fun D => D ∣ F), (mu D : ℂ)

/-- The Möbius factor itself removes the squarefree condition exactly. -/
theorem copSigned_split {mu : R3 → ℤ} (hmu : IsMobius3 mu)
    (ha : a.Monic) (hf : F.Monic) {Md : Finset R3} (hMd : Box Md d) :
    (if Squarefree F ∧ IsCoprime a F then
      ((∑ D ∈ Md.filter (fun D => (a*F) %ₘ D = 0), mu ((a*F) /ₘ D) : ℤ) : ℂ) else 0) =
      copScreen a F * (mu F : ℂ) *
        ∑ U ∈ copFixed a d, (mu (a /ₘ U) : ℂ) * copSigned mu (copBox (d-U.natDegree)) F := by
  by_cases h : Squarefree F ∧ IsCoprime a F
  · rw [ite_eq_left h, (copScreen_spec a F).1 h.2.symm, one_mul,
      mu05_sum_box hmu ha hf h.2 h.1 hMd copBox copBox_spec, Int.cast_mul, mul_comm]
    simp only [Int.cast_sum, Int.cast_mul, copFixed, copSigned]
  rw [ite_eq_right h]
  by_cases hs : Squarefree F
  · have hc : ¬IsCoprime F a := fun h' => h ⟨hs,h'.symm⟩
    rw [(copScreen_spec a F).2 hc, zero_mul, zero_mul]
  rw [((hmu F).2 hf.ne_zero).2 hs, Int.cast_zero, mul_zero, zero_mul]

variable {ι κ : Type*} {s : Finset ι} {x : ι → R3} {K : ℝ}

theorem copTwists.congr {W W' : ι → ℂ} (hW : copTwists s x W K)
    (he : ∀ i ∈ s, W i = W' i) : copTwists s x W' K := by
  intro ψ hp
  exact le_trans (le_of_eq (congrArg norm (sum_congr rfl fun i hi =>
    congrArg (fun z => z * ψ (x i)) (he i hi).symm))) (hW ψ hp)

theorem copTwists.scale {W : ι → ℂ} (hW : copTwists s x W K)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : copTwists s x (fun i => z * W i) K := by
  intro ψ hp
  simp_rw [mul_assoc]
  rw [← mul_sum, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hW ψ hp)

theorem copTwists.sum (T : Finset κ) (W : κ → ι → ℂ)
    (hW : ∀ j ∈ T, copTwists s x (W j) K) :
    copTwists s x (fun i => ∑ j ∈ T, W j i) ((T.card:ℝ) * K) := by
  intro ψ hp
  simp_rw [sum_mul]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := T) (fun j hj => hW j hj ψ hp)

def copLoss (H : R3) : ℝ := (2:ℝ)^(normalizedFactors H).toFinset.card

namespace Data

def movingSum (P : Data n d e) (a b F G : R3) (Sd Se : Finset R3) : ℂ :=
  ∑ z ∈ (movingPairs05 Sd Se a b P.h).filter (fun z => z.1 ∣ F ∧ z.2 ∣ G),
    (P.mu z.1 : ℂ) * (P.mu z.2 : ℂ)

def movingWeight (P : Data n d e) (a b u v : R3) (N : ℕ) (Sd Se : Finset R3) (x : R3) : ℂ :=
  ((3:ℂ)^N)⁻¹ * (P.mu (b*x+u):ℂ) * (P.mu (C P.lam*a*x+v):ℂ) *
    P.movingSum a b (b*x+u) (C P.lam*a*x+v) Sd Se

/-- Input at a fixed pair of repeated factors. All moving divisor degrees up
to the original degrees are allowed, and no coprimality mask appears here. -/
def MovingBound (P : Data n d e) (a b u v : R3) (N : ℕ) (S : Finset R3) (K : ℝ) : Prop :=
  ∀ (Sd Se : Finset R3) (d' e' : ℕ), d' ≤ d → e' ≤ e → Box Sd d' → Box Se e' →
    copTwists S (fun x => x-X^N) (P.movingWeight a b u v N Sd Se) K

def screenedWeight (P : Data n d e) (a b u v : R3) (N : ℕ) (U V x : R3) : ℂ :=
  ((P.mu (a /ₘ U) : ℂ) * (P.mu (b /ₘ V) : ℂ)) *
    (P.movingWeight a b u v N (copBox (d-U.natDegree)) (copBox (e-V.natDegree)) x *
      copScreen a (b*x+u) * copScreen b (C P.lam*a*x+v) * P.J (a*(b*x+u)))

def movingCost (P : Data n d e) (a b : R3) (K : ℝ) : ℝ :=
  ((copFixed a d).card:ℝ) * ((copFixed b e).card *
    (copLoss P.h * (copLoss b * (copLoss a * K))))

/-- Triangle inequality only on the fixed parts and the local Fourier
expansions. There is no extraneous factor for the moving divisor boxes. -/
theorem MovingBound.screened {P : Data n d e} {S : Finset R3}
    (hM : P.MovingBound a b u v N S K) (ha : a.Monic) (hb : b.Monic) :
    copTwists S (fun x => x-X^N)
      (fun x => ∑ U ∈ copFixed a d, ∑ V ∈ copFixed b e, P.screenedWeight a b u v N U V x)
      (P.movingCost a b K) := by
  refine copTwists.sum (copFixed a d)
    (fun U x => ∑ V ∈ copFixed b e, P.screenedWeight a b u v N U V x) (fun U _ => ?_)
  refine copTwists.sum (copFixed b e) (P.screenedWeight a b u v N U) (fun V _ => ?_)
  have hs := hM _ _ _ _ (Nat.sub_le d U.natDegree) (Nat.sub_le e V.natDegree)
    (copBox_spec _) (copBox_spec _)
  have hz : ‖(P.mu (a /ₘ U) : ℂ) * (P.mu (b /ₘ V) : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mu_bound P.hmu _)).trans (mu_bound P.hmu _)
  exact (hs.rows ha.ne_zero hb.ne_zero P.hh (copScreen_spec a) (copScreen_spec b)
    P.hc u v P.lam).scale hz

end Data
end
end Chowla05

namespace Chowla05
open Chowla02 Polynomial Finset UniqueFactorizationMonoid

variable {n d e k : ℕ} {a b : R3} {K : ℝ}

theorem copFixed_card (ha : a ≠ 0) (hd : a.natDegree ≤ n)
    (hk : 0 < k) (hn : divThreshold 1 k ≤ n) (d : ℕ) :
    (copFixed a d).card ≤ 3^(n/k) := by
  refine divUniform (by decide : 0 < 1) hk hn ha (by simpa using hd) ?_
  exact fun _ hU => ((mem_monicDivisors05 ha).mp (mem_filter.mp hU).1).2

theorem copLoss_bound (ha : a ≠ 0) (hd : a.natDegree ≤ n)
    (hk : 0 < k) (hn : divThreshold 1 k ≤ n) :
    copLoss a ≤ (3:ℝ)^(n/k) := by
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) _).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (copInd_card_uniform ha hk hn hd)

theorem Data.movingCost_bound (P : Data n d e) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : a.natDegree ≤ n) (he : b.natDegree ≤ n)
    (hk : 0 < k) (hn : divThreshold 1 k ≤ n) (hK : 0 ≤ K) :
    P.movingCost a b K ≤ (3:ℝ)^(5*(n/k)) * K := by
  let T := (3:ℝ)^(n/k)
  have hT : (3:ℝ)^(5*(n/k)) * K = T * (T * (T * (T * (T * K)))) := by
    rw [mul_comm 5, pow_mul]
    unfold T
    ring
  have h₁ : ((copFixed a d).card:ℝ) ≤ T := by
    unfold T
    exact_mod_cast copFixed_card ha hd hk hn d
  have h₂ : ((copFixed b e).card:ℝ) ≤ T := by
    unfold T
    exact_mod_cast copFixed_card hb he hk hn e
  rw [hT, movingCost]
  have h₃ := copLoss_bound P.hh P.shift_degree hk hn
  have h₄ := copLoss_bound hb he hk hn
  have h₅ := copLoss_bound ha hd hk hn
  unfold copLoss at *
  gcongr

end Chowla05

/- Row05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {M L F G p : R3} {P : Finset (R3 × R3)} {N K : ℕ}

def row (P : Finset (R3 × R3)) (w : R3 × R3 → ℂ) (F G : R3) : ℂ :=
  ∑ z ∈ P.filter (fun z => z.1 ∣ F ∧ z.2 ∣ G), w z

def clean (P : Finset (R3 × R3)) (M L : R3) : Finset (R3 × R3) :=
  P.filter fun z => IsCoprime z.1 M ∧ IsCoprime z.2 L

def away (P : Finset (R3 × R3)) (S : Finset R3) : Finset (R3 × R3) :=
  P.filter fun z => ∀ Q ∈ S, ¬Q ∣ z.1*z.2

theorem row_bound (hK : Sparse.DivCap N K)
    (hF : F ≠ 0) (hG : G ≠ 0) (hf : F.natDegree ≤ N) (hg : G.natDegree ≤ N)
    {w : R3 × R3 → ℂ} (hw : ∀ z ∈ P, ‖w z‖ ≤ 1) :
    ‖row P w F G‖ ≤ (K:ℝ)^2 := by
  let Q := P.filter fun z => z.1 ∣ F ∧ z.2 ∣ G
  have hs : Q ⊆ shortDivs (N+1) F ×ˢ shortDivs (N+1) G := by
    intro z hz
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨Sparse.shortDivs_mem hF hf h₁,Sparse.shortDivs_mem hG hg h₂⟩
  have hq : Q.card ≤ K^2 := by
    refine (card_le_card hs).trans ?_
    rw [card_product,sq]
    exact Nat.mul_le_mul (hK F hF hf _) (hK G hG hg _)
  refine (norm_sum_le _ _).trans (le_trans (sum_le_card_nsmul Q _ 1
    fun z hz => hw z (mem_filter.mp hz).1) ?_)
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast hq

theorem row_clean (hF : IsCoprime F M) (hG : IsCoprime G L) (w : R3 × R3 → ℂ) :
    row P w F G = row (clean P M L) w F G := by
  unfold row
  congr 1
  ext z
  simp only [clean, mem_filter]
  exact ⟨fun h => ⟨⟨h.1,hF.of_isCoprime_of_dvd_left h.2.1,
    hG.of_isCoprime_of_dvd_left h.2.2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

theorem row_away {S : Finset R3} (hi : ∀ Q ∈ S, Irreducible Q)
    (hf : ∀ Q ∈ S, ¬ Q ∣ F ∧ ¬ Q ∣ G) (w : R3 × R3 → ℂ) :
    row P w F G = row (away P S) w F G := by
  unfold row
  congr 1
  ext z
  simp only [away, mem_filter]
  refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  intro Q hQ hd
  rcases (hi Q hQ).prime.dvd_or_dvd hd with h₁ | h₂
  · exact (hf Q hQ).1 (h₁.trans h.2.1)
  · exact (hf Q hQ).2 (h₂.trans h.2.2)

theorem row_swap (P : Finset (R3 × R3)) (w : R3 × R3 → ℂ) (F G : R3) :
    row (P.image Prod.swap) (w ∘ Prod.swap) G F = row P w F G := by
  rw [row,row, filter_image, sum_image Prod.swap_injective.injOn]
  simp only [Prod.fst_swap,Prod.snd_swap,Function.comp_apply,Prod.swap_swap,and_comm]

theorem row_nonzero (hW : W M F ≠ 0) (w : R3) : F + M*w^3 ≠ 0 := by
  intro h
  have he := W_add_cube M F w
  rw [h] at he
  exact hW (by rw [← he]; simp [W])

end
end Chowla05

/- Drop05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {m q j u N K : ℕ} {A B F G : R3} {P : Finset (R3 × R3)} {L : R3 × R3 → ℂ}

theorem clean_family (h : ∀ z ∈ P, Squarefree z.1 ∧ Squarefree z.2 ∧
    IsCoprime z.1 z.2 ∧ (z.1*z.2).natDegree = q) (A B : R3) :
    Sparse.Family A B q (clean P A B) := by
  constructor
  intro z hz
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h z hz
  exact ⟨h₃,h₄,h₅,h₁,h₂,h₆⟩

theorem away_family (h : Sparse.Family A B q P) (S : Finset R3) :
    Sparse.Family A B q (away P S) :=
  ⟨fun z hz => h.valid z (mem_filter.mp hz).1⟩

theorem clean_row (ha : IsCoprime F A) (hb : IsCoprime G B)
    (P : Finset (R3 × R3)) (L : R3 × R3 → ℂ) (w : R3) :
    row P L (F+A*w^3) (G+B*w^3) = Sparse.weight A F B G (clean P A B) L w := by
  have add (x y : R3) (hc : IsCoprime x y) : IsCoprime (x+y*w^3) y := by
    obtain ⟨s,t,hst⟩ := hc
    exact ⟨s,t-s*w^3,Eq.trans (by ring) hst⟩
  exact row_clean (add F A ha) (add G B hb) L

theorem weight_bound (hK : Sparse.DivCap N K)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (hf : F.natDegree ≤ N) (hg : G.natDegree ≤ N)
    (ha : A.natDegree+3*m ≤ N) (hb : B.natDegree+3*m ≤ N)
    (hL : ∀ z ∈ P, ‖L z‖ ≤ 1) (w : V3 m) :
    ‖Sparse.weight A F B G P L w.val‖ ≤ (K:ℝ)^2 := by
  have hw : w.val.natDegree ≤ m := by
    by_cases hz : w.val = 0
    · simp [hz]
    exact ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp w.property)).le
  refine row_bound hK (row_nonzero h₁ _) (row_nonzero h₂ _) ?_ ?_ hL
  · exact (natDegree_add_le _ _).trans (max_le hf
      (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)))
  · exact (natDegree_add_le _ _).trans (max_le hg
      (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)))

theorem drop_even [Fintype (V3 m)] (E : Finset R3) (_hj : j ≤ m)
    (hE : ∀ Q ∈ E, Irreducible Q ∧ j ≤ Q.natDegree)
    (c : R3 → R3) (f g : V3 m → ℂ) {R : ℝ} (hr : 0 ≤ R)
    (hf : ∀ w, ‖f w‖ ≤ R) (hg : ∀ w, ‖g w‖ ≤ R)
    (he : ∀ w : V3 m, (∀ Q ∈ E, ¬ Q ∣ w.val+c Q) → f w = g w) :
    ‖∑ w, f w‖ ≤ ‖∑ w, g w‖ + 2*E.card*R*(3:ℝ)^(m-j) := by
  let D (Q : R3) := univ.filter fun w : V3 m =>
    AdjoinRoot.mk Q w.val = -AdjoinRoot.mk Q (c Q)
  have hcard : (E.biUnion D).card ≤ E.card * 3^(m-j) := by
    refine card_biUnion_le_card_mul E D _ fun Q hq => ?_
    refine (moment_box_fiber_card m (hE Q hq).1 (-AdjoinRoot.mk Q (c Q))).trans ?_
    exact Nat.pow_le_pow_right (by decide) (by have := (hE Q hq).2; omega)
  refine (drop_on (E.biUnion D) hr f g hf hg ?_).trans (add_le_add le_rfl ?_)
  · intro w hw
    apply he w
    intro Q hQ h
    apply hw
    refine mem_biUnion.mpr ⟨Q,hQ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [eq_neg_iff_add_eq_zero,← map_add]
    exact AdjoinRoot.mk_eq_zero.mpr h
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
      (by positivity : 0 ≤ 2*R)).trans_eq ?_
    push_cast
    ring

end Chowla05

/- Error05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {m q j u N K k r : ℕ} {A B F G : R3} {P : Finset (R3 × R3)} {L : R3 × R3 → ℂ}

theorem error_merge {X Y Z H R : ℝ} (hu : u ≤ j) (hj : j ≤ m) (hR : 0 ≤ R)
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ 2*r)
    (hf : X ≤ Y + 2*a*R*(3:ℝ)^(m-j)) (hg : Y ≤ Z + 4*b*R*(3:ℝ)^(m-j))
    (hz : Z*3^u ≤ H*3^m) :
    X*3^u ≤ (H+(2*k+8*r)*R)*3^m := by
  have ht : (3:ℝ)^(m-j)*3^u ≤ 3^m := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : X ≤ Z + (2*(a:ℝ)+4*b)*R*3^(m-j) := by linarith
  refine (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 3^u)).trans ?_
  rw [add_mul,add_mul H,mul_assoc ((2*(a:ℝ)+4*b)*R)]
  have hc : 2*(a:ℝ)+4*b ≤ 2*k+8*r := by
    exact_mod_cast (show 2*a+4*b ≤ 2*k+8*r by omega)
  exact add_le_add hz (mul_le_mul (mul_le_mul_of_nonneg_right hc hR) ht
    (by positivity) (by positivity))

theorem moving_errors [Fintype (V3 m)] {S E : Finset R3} (hu : u ≤ j) (hj : j ≤ m)
    (hS : ∀ Q ∈ S, Irreducible Q ∧ j ≤ Q.natDegree) (he : E.card ≤ k)
    (hE : ∀ Q ∈ E, Irreducible Q ∧ j ≤ Q.natDegree) (hs : S.card ≤ 2*r)
    (hK : Sparse.DivCap N K) (ha : IsCoprime F A) (hb : IsCoprime G B)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (hd₁ : A.natDegree+3*m ≤ N) (hd₂ : B.natDegree+3*m ≤ N)
    (hf : F.natDegree ≤ N) (hg : G.natDegree ≤ N)
    (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (c : R3 → R3) (f g : V3 m → ℂ) (huf : ∀ w, ‖f w‖ ≤ 1) (hug : ∀ w, ‖g w‖ ≤ 1)
    (hfg : ∀ w : V3 m, (∀ Q ∈ E, ¬ Q ∣ w.val+c Q) → f w = g w)
    {H : ℝ} (hshort :
      ‖∑ w : V3 m, Sparse.weight A F B G (away P S) L w.val * g w‖ * 3^u ≤ H * 3^m) :
    ‖∑ w : V3 m, Sparse.weight A F B G P L w.val * f w‖ * 3^u ≤
      (H+(2*k+8*r)*(K:ℝ)^2)*3^m := by
  let y (w : V3 m) := Sparse.weight A F B G P L w.val * g w
  have bound (Q : Finset (R3 × R3)) (hq : Q ⊆ P) (t : V3 m → ℂ)
      (ht : ∀ w, ‖t w‖ ≤ 1) (w : V3 m) :
      ‖Sparse.weight A F B G Q L w.val * t w‖ ≤ (K:ℝ)^2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ht w)).trans
      (weight_bound hK h₁ h₂ hf hg hd₁ hd₂ (fun z hz => hL z (hq hz)) w)
  refine error_merge (Y := ‖∑ w, y w‖) hu hj (by positivity) he hs ?_ ?_ hshort
  · exact drop_even E hj hE c _ _ (by positivity)
      (bound P Subset.rfl f huf) (bound P Subset.rfl g hug)
      (fun w hw => congrArg (_ * ·) (hfg w hw))
  · exact drop_hits S hj hS ha hb (by positivity) _ _
      (bound P Subset.rfl g hug) (bound _ (filter_subset _ _) g hug)
      (fun w hw => congrArg (· * g w) (row_away (P := P) (fun Q h => (hS Q h).1) hw L))

theorem rough_card {S : Finset R3} (hj : 0 < j) (hr : 2*m ≤ r*j)
    (hS : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q)
    (hdeg : ∀ Q ∈ S, j ≤ Q.natDegree)
    (h : (∏ Q ∈ S,Q).natDegree ≤ 4*m) : S.card ≤ 2*r := by
  apply (Nat.mul_le_mul_right_iff hj).mp
  calc
    _ = ∑ _Q ∈ S, j := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ Q ∈ S, Q.natDegree := sum_le_sum hdeg
    _ = (∏ Q ∈ S,Q).natDegree :=
      (natDegree_prod _ _ (fun Q h => (hS Q h).1.ne_zero)).symm
    _ ≤ 2*r*j := by rw [mul_assoc]; omega

end Chowla05

/- Grouped05 -/
/- Adapted from Task02 WitnessGrouped. The divisor labels stay in the
   sum through the common ratio count. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {m W U k r q : ℕ} {D : Finset (R3 × R3)} {A X B Y : R3}
  {L : R3 × R3 → ℂ} [Fintype (V3 m)]

theorem grouped {S : Finset R3} (hP : Sparse.Family A B q D) (hL : ∀ z ∈ D, ‖L z‖ ≤ 1)
    (h₁ : Chowla02.W A X ≠ 0) (h₂ : Chowla02.W B Y ≠ 0)
    (ha : A.natDegree ≤ 6*m) (hf : X.natDegree ≤ 6*m)
    (hb₀ : B.natDegree ≤ 6*m) (hg : Y.natDegree ≤ 6*m)
    (hdq : q+4*U ≤ m) (hs : 3*q+W ≤ m)
    (hU : 0 < U) (hWU : W ≤ U) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (a : R3 → R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (_hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+2*q+W ≤ 4*m) :
    ‖∑ w : V3 m, Sparse.weight A X B Y (away D S) L w.val * (χ w * ((∏ P ∈ T, F P w.val) *
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ))))‖ * 3^(m/Sparse.fixedDen r (k+1)) ≤
      Sparse.fixedConstant r (k+1) * 3^m := by
  let _ : ∀ P : S, Fact (Irreducible P.val) := fun P => ⟨(hS P.val P.property).2⟩
  let _ : ∀ P : S, Fintype (AdjoinRoot P.val) := fun P => by
    have : Module.Finite (ZMod 3) (AdjoinRoot P.val) :=
      (hS P.val P.property).1.finite_adjoinRoot
    have : Finite (AdjoinRoot P.val) := Module.finite_of_finite (ZMod 3)
    exact Fintype.ofFinite _
  let _ : ∀ P : S, DecidableEq (AdjoinRoot P.val) := fun P => Classical.decEq _
  obtain ⟨c,hc⟩ := pelletCRT S hS a
  simp_rw [hc]
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hU S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hl : W ≤ (∏ P ∈ S,P).natDegree := by
    obtain ⟨P,hP⟩ := hne
    rw [natDegree_prod _ _ (fun Q hQ => (hS Q hQ).1.ne_zero)]
    exact (hWP P hP).trans (single_le_sum (f := fun Q : R3 => Q.natDegree)
      (fun _ _ => Nat.zero_le _) hP)
  have hh : ∀ X : C, (∏ P ∈ X.val,P).natDegree + W ≤ 3*U :=
    fun X => (Nat.add_le_add_left hWU _).trans (hdeg X)

  have haway : ∀ z ∈ away D S, IsCoprime (z.1*z.2) (∏ p ∈ S,p) := by
    intro z hz
    exact (IsCoprime.prod_left fun p h => (hS p h).2.coprime_iff_not_dvd.mpr
      ((mem_filter.mp hz).2 p h)).symm
  have h := Sparse.fixed_bound S (away_family hP S) haway L (fun z hz => hL z (mem_filter.mp hz).1)
    h₁ h₂ ha hf hb₀ hg (t := 3*U) (by omega) hs hl (by omega) hj
    (fun V : C => ∏ p ∈ V.val, p) hh (fun V : C => fun x => ∏ p ∈ V.val, F p x)
    hb' hp' χ c hS hne hcop' (by omega) hWP hr hm
  simpa only [diffWeighted,hprod] using h

end Chowla05

/- MovingPellet05 -/
/- Adapted from Task02 PelletShort. Both moving-divisor sums are retained. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
variable {D A B C X Y : R3} {S T E : Finset R3} {m W U k r N K q : ℕ}
  {Pairs : Finset (R3 × R3)} {L : R3 × R3 → ℂ} [Fintype (V3 m)]

theorem movingPellet
    (hP : Sparse.Family A C q Pairs) (hL : ∀ z ∈ Pairs, ‖L z‖ ≤ 1)
    (h₁ : Chowla02.W A X ≠ 0) (h₂ : Chowla02.W C Y ≠ 0)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (ha : A.natDegree ≤ 6*m) (hX : X.natDegree ≤ 6*m)
    (hb₀ : C.natDegree ≤ 6*m) (hY : Y.natDegree ≤ 6*m)
    (hK : Sparse.DivCap N K) (hn : 9*m ≤ N)
    (hdq : q+4*U ≤ m) (hq : 3*q+W ≤ m) (hW : 0 < W)
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (hne : S.Nonempty) (hsw : ∀ P ∈ S, W ≤ P.natDegree)
    (htU : ∀ P ∈ T, P.natDegree ≤ U) (heU : ∀ P ∈ E, U < P.natDegree)
    (hU : 0 < U) (hWU : W ≤ U) (hk : D.natDegree+B.natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hl : (∏ P ∈ S,P).natDegree + 6*U + 2*q + W ≤ 4*m)
    (a b : R3 → R3) (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, Sparse.weight A X C Y Pairs L w.val * (χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val))‖ *
      3^(m/Sparse.fixedDen r (k+1)) ≤
        (Sparse.fixedConstant r (k+1)+(2*k+8*r)*(K:ℝ)^2) * 3^m := by
  obtain ⟨hS,hT,hE,ht,he'⟩ := pelletSupplies hd hb hu
  have hc : E.card ≤ k := by
    apply (Nat.mul_le_mul_right_iff hU).mp
    calc
      _ = ∑ _P ∈ E, U := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := (sum_le_sum (fun P hP => (heU P hP).le)).trans (he'.trans hk)
  have hcop (P : R3) (hp : P ∈ S) (Q : R3) (hq : Q ∈ T) : IsCoprime P Q := by
    refine (hS P hp).2.coprime_iff_not_dvd.mpr fun h => ?_
    have heq := eq_of_monic_of_associated (hS P hp).1 (hT Q hq).1
      ((hS P hp).2.associated_of_dvd (hT Q hq).2 h)
    exact disjoint_left.mp hst hp (heq.symm ▸ hq)
  obtain ⟨c,hc'⟩ := pelletSplit hd hb hst he hu hs hev a b
  let F (P x : R3) := pelletTerm D A a P x * pelletTerm B C b P x
  have hF (P x : R3) : ‖F P x‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletTerm_unit A a P x hd)).trans
      (pelletTerm_unit C b P x hb)
  have hp (P : R3) (_ : P ∈ T) (x y : R3) (h : P ∣ x-y) : F P x = F P y :=
    congrArg₂ (· * ·) (pelletTerm_periodic A a hd h) (pelletTerm_periodic C b hb h)
  let f (w : V3 m) := χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val)
  let g (w : V3 m) := χ w * ((∏ P ∈ T, F P w.val) *
    (∏ P ∈ S, (FqtPellet.eta P (w.val+c P) : ℂ)))
  have hf (w : V3 m) : ‖f w‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletProduct_norm hd a _)).trans
      (pelletProduct_norm hb b _)
  have hg (w : V3 m) : ‖g w‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod, norm_prod]
    refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => hF P _)).trans ?_
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
    have hq : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1,rfl⟩
    rw [← FqtPellet.eta_res hq (hS P hP).1 (hS P hP).2, Complex.norm_intCast]
    exact quad_abs_le_one _

  have hshort := grouped hP hL h₁ h₂ ha hX hb₀ hY hdq hq hU hWU T htU (ht.trans hk)
    hcop F (fun P _ => hF P) hp χ c hS hne hsw hr hm hw hl
  have hcard := rough_card hW hm hS hsw (by omega)
  have hstep : m/Sparse.fixedDen r (k+1) ≤ W := by
    have hp : 0 < 2^(k+1) := by positivity
    have hden : 4*r*r ≤ Sparse.fixedDen r (k+1) := by
      unfold Sparse.fixedDen
      exact le_trans (Nat.mul_le_mul_right _ (by omega : 4*r ≤ 16*r))
        (Nat.le_mul_of_pos_right _ hp)
    exact (Nat.div_le_div_left hden (by positivity)).trans
      ((diffFixedExponent hr hm).1.trans (Nat.div_le_self _ _))
  exact moving_errors hstep (by omega) (fun Q h => ⟨(hS Q h).2,hsw Q h⟩)
    hc (fun Q h => ⟨hE Q h,hWU.trans (heU Q h).le⟩) hcard hK hA hC h₁ h₂ (by omega)
    (by omega) (by omega) (by omega) hL c f g hf hg
    (fun w h => congrArg (χ w * ·) (hc' w.val h)) hshort

end Chowla05

/- Fixed05 -/
namespace Chowla05
open Chowla02

def Fixed (η : ℝ) (n d e : ℕ) :=
  19 * ((d:ℝ) + e) + 6 * min (d:ℝ) (e:ℝ) ≤ (1-η)*n

def Triangle (η : ℝ) (n d e : ℕ) :=
  18 * ((d:ℝ) + e) ≤ (1-η)*n

def Square (σ : ℝ) (n d e : ℕ) :=
  max (d:ℝ) (e:ℝ) ≤ (1/6-σ)*n

def Exponential (R : ℕ → ℕ → ℕ → Prop) :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n d e : ℕ, 1 ≤ n → R n d e →
    ∀ A : Data n d e, ‖A.val‖ ≤ K * (3:ℝ)^(-(c*(n:ℝ)))

def LogBound (R : ℕ → ℕ → ℕ → Prop) :=
  ∃ K : ℝ, 0 < K ∧ ∀ n d e : ℕ, 2 ≤ n → R n d e →
    ∀ A : Data n d e, ‖A.val‖ ≤ K * (Real.log n / n)^4

theorem fixed_exponential (η : ℝ) (hη : 0 < η) (hη' : η < 1) : Exponential (Fixed η) := by
  obtain ⟨K,c,hK,hc,H⟩ := (Chowla02.remaining.mp Chowla02.task02) η hη hη'
  obtain ⟨K',hK',habs⟩ := copInd_absorb hK hc
  refine ⟨K',c/2,hK',by positivity,?_⟩
  intro n d e hn hr A
  unfold Fixed at hr
  have hde : d+e ≤ n := by
    have h₀ : 0 ≤ min (d:ℝ) (e:ℝ) := le_min (by positivity) (by positivity)
    have hs : (d:ℝ) + e ≤ n := by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hs
  refine le_trans (A.transfer hde (B := K * (3:ℝ)^(-(c*(n:ℝ)))) (by positivity) ?_)
    (habs n A.h A.hh A.shift_degree)
  intro MA hMA D M a b hD hd hM he hDM hcop hab hf
  exact H n d e hn hde hr MA hMA A.mu A.hmu D M a b A.h A.lam A.hl A.hh
    hD hd hM he hDM hcop hab hf

theorem fixed_loss (d e : ℝ) :
    19*(d+e) + 6*min d e = 18*(d+e) + ((d+e) + 6*min d e) := by ring

theorem diagonal_gap : Triangle (1/10) 200 5 5 ∧ ¬ Fixed 0 200 5 5 := by
  norm_num [Triangle,Fixed]

theorem triangleExponential_iff : Macro ↔ ∀ η : ℝ, 0 < η → η < 1 → Exponential (Triangle η) := by
  constructor
  · intro H η hη hη'
    obtain ⟨K,c,hK,hc,h⟩ := H η hη hη'
    refine ⟨K,c,hK,hc,?_⟩
    intro n d e hn hr A
    exact h n d e hn hr A.Mn A.Md A.Me A.hMn A.hMd A.hMe A.mu A.hmu A.lam A.h
      A.hl A.hh A.hs A.J A.hc A.ψ A.hp.1 A.hp.2.1 A.hp.2.2
  · intro H η hη hη'
    obtain ⟨K,c,hK,hc,h⟩ := H η hη hη'
    refine ⟨K,c,hK,hc,?_⟩
    intro n d e hn hr Mn Md Me hMn hMd hMe mu hm lam t hl ht hs J hj ψ h0 hψ hu
    exact h n d e hn hr ⟨Mn,Md,Me,hMn,hMd,hMe,mu,hm,lam,t,hl,ht,hs,J,hj,ψ,h0,hψ,hu⟩

theorem sieve_iff : Sieve ↔ ∀ σ δ : ℝ, 0 < σ → σ < 1/6 → 0 < δ → δ < 1/2 →
    LogBound (Square σ) := by
  constructor
  · intro H σ δ hs hs' hd hd'
    obtain ⟨K,hK,h⟩ := H σ δ hs hs' hd hd'
    refine ⟨K,hK,?_⟩
    intro n d e hn hr A
    exact h n d e hn hr A.Mn A.Md A.Me A.hMn A.hMd A.hMe A.mu A.hmu A.lam A.h
      A.hl A.hh A.hs A.J A.hc A.ψ A.hp.1 A.hp.2.1 A.hp.2.2
  · intro H σ δ hs hs' hd hd'
    obtain ⟨K,hK,h⟩ := H σ δ hs hs' hd hd'
    refine ⟨K,hK,?_⟩
    intro n d e hn hr Mn Md Me hMn hMd hMe mu hm lam t hl ht hsh J hj ψ h0 hψ hu
    exact h n d e hn hr ⟨Mn,Md,Me,hMn,hMd,hMe,mu,hm,lam,t,hl,ht,hsh,J,hj,ψ,h0,hψ,hu⟩

theorem remaining : Task05 ↔ Macro ∧ Sieve :=
  task05_iff.trans ⟨fun h => h.2.2, fun h => ⟨windows,algebra,h⟩⟩

end Chowla05

/- Region05 -/
namespace Chowla05

theorem exp_to_log {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      (3:ℝ)^(-(c*x)) ≤ B * (Real.log x / x)^4 := by
  let a := Real.log 3 * c
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨24 / (a * Real.log 2)^4, by positivity, ?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h₁ : (a*x)^4 / 24 ≤ Real.exp (a*x) := by
    simpa only [show (↑(Nat.factorial 4):ℝ) = 24 by norm_num [Nat.factorial]] using
      Real.pow_div_factorial_le_exp (a*x) (mul_nonneg ha.le hx'.le) 4
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3),
    ← mul_assoc]
  calc
    _ ≤ ((a*x)^4 / 24)⁻¹ := by
      change (Real.exp (a*x))⁻¹ ≤ _
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h₁
    _ = 24 / (a * Real.log 2)^4 * (Real.log 2 / x)^4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlog hx'.le) _) (by positivity)

theorem Exponential.mono {P Q : ℕ → ℕ → ℕ → Prop} (H : Exponential P)
    (h : ∀ n d e, 1 ≤ n → Q n d e → P n d e) : Exponential Q := by
  obtain ⟨K,c,hK,hc,hb⟩ := H
  exact ⟨K,c,hK,hc,fun n d e hn hQ => hb n d e hn (h n d e hn hQ)⟩

theorem Exponential.logBound {P : ℕ → ℕ → ℕ → Prop} (H : Exponential P) : LogBound P := by
  obtain ⟨K,c,hK,hc,hb⟩ := H
  obtain ⟨B,hB,ht⟩ := exp_to_log hc
  refine ⟨K*B,by positivity,?_⟩
  intro n d e hn hp A
  rw [mul_assoc]
  exact (hb n d e (by omega) hp A).trans
    (mul_le_mul_of_nonneg_left (ht n (by exact_mod_cast hn)) hK.le)

theorem fixed_square (σ : ℝ) (hs : 1/6-1/44 < σ) (hu : σ < 1/6) :
    LogBound (Square σ) := by
  let η := 1 - 44 * (1/6 - σ)
  have hη : 0 < η := by unfold η; linarith
  have hη' : η < 1 := by unfold η; linarith
  refine ((fixed_exponential η hη hη').mono ?_).logBound
  intro n d e _ h
  obtain ⟨hd,he⟩ := max_le_iff.mp h
  unfold Fixed
  dsimp [η]
  linarith [min_le_left (d:ℝ) (e:ℝ)]

theorem fixed_triangle (η : ℝ) (he : 2/11 < η) (hu : η < 1) :
    Exponential (Triangle η) := by
  refine (fixed_exponential ((11*η-2)/9) (by linarith) (by linarith)).mono ?_
  intro n d e _ h
  unfold Fixed
  unfold Triangle at h
  linarith [min_le_left (d:ℝ) (e:ℝ), min_le_right (d:ℝ) (e:ℝ)]

end Chowla05

/- Branches05 -/
namespace Chowla05

def BranchI (N x y z : ℝ) : Prop := max (6*x+y+4*z) (11/2*x+y+6*z) ≤ N
def BranchII (N x y z : ℝ) : Prop := 7*x-y/2+6*z ≤ N
def BranchIII (n N x y z : ℝ) : Prop := x ≤ n/40 ∧ 11/2*x-y/2+6*z ≤ N
def BranchIV (N x y z : ℝ) : Prop := 7*x+y+2*z ≤ N ∧ 11/2*x-y/2+6*z ≤ N

theorem branchIV_only : BranchIV 194 18 14 17 ∧ ¬ BranchI 200 18 14 17 ∧
    ¬ BranchII 200 18 14 17 ∧ ¬ BranchIII 200 200 18 14 17 := by
  norm_num [BranchIV,BranchI,BranchII,BranchIII,max_le_iff]

/-- The small opposite degree in the first case of the sieve assembly. -/
theorem small_opposite {n σ x y r : ℝ} (hn : 0 ≤ n) (hs : 0 < σ)
    (he : r ≤ σ/2*n) (hu : r ≤ n/100) (hy : y < r/2) (_hyx : y ≤ x)
    (hx : x ≤ (1/6-σ)*n) :
    18*(x+y) ≤ (1-1/2)*n ∨
      (r/2 ≤ x-y ∧ BranchI ((1-5*σ)*n) x y 0) := by
  rcases le_or_gt x r with h|h
  · left
    linarith
  · right
    have : 0 ≤ σ*n := mul_nonneg hs.le hn
    refine ⟨by linarith, max_le ?_ ?_⟩ <;> linarith

theorem remainder_branch {n σ x z j : ℝ} (hn : 0 ≤ n) (hs : 0 < σ)
    (hj : j ≤ σ*n/5) (hx : x ≤ 2*j) (hz : z ≤ (1/6-σ)*n) :
    BranchII ((1-3*σ)*n) x 0 z := by
  unfold BranchII
  linarith [mul_nonneg hs.le hn]

theorem sieve_budget {n σ d e j : ℝ} (hn : 0 ≤ n) (hs : 0 < σ)
    (hj : j ≤ σ*n/5) (hde : max d e ≤ (1/6-σ)*n) :
    4*j ≤ n-d-e ∧ 14*j + 6*max d e ≤ (1-3*σ)*n := by
  have h := max_le_iff.mp hde
  constructor <;> linarith [mul_nonneg hs.le hn]

/-- With a and b the degrees of the repeated parts, q the allowance for
the two moving divisors, the ambient size and the larger slope both grow by q. -/
theorem enlarged_window {n a b q r : ℕ} {η : ℝ}
    (hr : 1 ≤ r) (_hη : 0 < η) (hab : b ≤ a) (hs : (a:ℝ)+b ≤ η*n/100)
    (ht : 18*(q:ℝ) ≤ (1-η)*n) (hc : 1000*(r:ℝ) ≤ η*n/2) :
    Chowla02.Window (n+q) (a+q) b r ∧ n+q-(a+q)-b = n-a-b := by
  refine ⟨⟨hr,?_⟩,by omega⟩
  rw [min_eq_right (by omega : b ≤ a+q)]
  have hu : 19*((a:ℝ)+q+b)+6*b+1000*r ≤ (n:ℝ)+q := by
    linarith [mul_nonneg _hη.le (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) a]
  exact_mod_cast hu

open Chowla02.Window
theorem moving_budget {n d e q r : ℕ} (H : Chowla02.Window n d e r) (hr : 100 ≤ r)
    (hq : q ≤ d) :
    3*q+r/10 ≤ m n d e r ∧ q+4*(r/2) ≤ m n d e r ∧
    2*(n-q)+2*r+r/2+2*q+6*(r/2)+r/10 ≤
      4*m n d e r + (wideA n d e r + wideV d e r) := by
  rw [H.wide_total.1,H.witness.2.2.1]
  have := H.budget
  unfold s m Δ
  omega

end Chowla05

/- AxisPellet05 -/
/- Adapted from Task02's two-row Pellet reduction. Here the actual degree of
   the second slope is d-q and d includes both moving divisors. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
variable {n d e r k l q K : ℕ} {M L a b f g p x h : R3} {I J S : Finset R3}
    {mu : R3 → ℤ} {ψ : R3 → ℂ} {Pairs : Finset (R3 × R3)} {v : R3 × R3 → ℂ}

noncomputable def localCost (k l K : ℕ) : ℝ :=
  Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ)*(K:ℝ)^2

def gain (m k l : ℕ) := m / Sparse.fixedDen l (k+1)

theorem movingAxisPellet
    (hK : Sparse.DivCap (12*n) K) (hq : q ≤ d)
    (hP : Sparse.Family (M*p) (L*p) q Pairs) (hv : ∀ z ∈ Pairs, ‖v z‖ ≤ 1)
    (hMF : IsCoprime f (M*p)) (hLG : IsCoprime g (L*p))
    (H : Window n d e r) (hr : 100 ≤ r)
    (he : M.natDegree = e) (hL : L.natDegree = d-q) (hi : Irreducible p)
    (hp : p.natDegree = r) (hf : f.natDegree = n-d) (hg : g.natDegree = n-e-q)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (hy : W (L*p) g ≠ 0)
    (hw : FiberWitness n d e r M L p f g h I J)
    (hdis : ∀ P ∈ FqtPellet.avoid (W (M*p) f) (M*p),
      P ∈ FqtPellet.avoid (W (L*p) g) (L*p) → P.natDegree ≤ r/2)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hm : 2*Window.m n d e r ≤ l*(r/10))
    [Fintype (V3 (Window.m n d e r))]
    (a b : R3 → R3) (χ : AddChar (V3 (Window.m n d e r)) ℂ) :
    ‖∑ w : V3 (Window.m n d e r), Sparse.weight (M*p) f (L*p) g Pairs v w.val * (χ w * (pelletProduct (W (M*p) f) (M*p) a w.val *
        pelletProduct (W (L*p) g) (L*p) b w.val))‖ *
      3^gain (Window.m n d e r) k l ≤ localCost k l K * 3^Window.m n d e r := by
  obtain ⟨P,_,hact,ho,hnd,hlo,hhi⟩ :=
    witness_active H he hi hp hf hd hz I hw.left hw.degree₁ hw.dvd₁ hw.cop
  have h₀ : pelletOne (W (M*p) f) (M*p) (W (L*p) g) (L*p) P Odd :=
    Or.inl ⟨hact,fun hv => hnd ((pelletAvoid_iff hy).mp hv).2.2.1,by rw [ho]; exact odd_one⟩
  obtain ⟨S,T,E,hst,he',hu,hs,hev,hne,hsw,htU,heU,hlarge⟩ :=
    pelletPartition (by omega : r/10 ≤ r/2) h₀ (by omega) (by omega) hdis
  have hdeg : (W (M*p) f).natDegree + (W (L*p) g).natDegree + 2 ≤ 2*(n-q)+2*r := by
    have h₁ := W_natDegree_le (M*p) f
    have h₂ := W_natDegree_le (L*p) g
    have h₃ : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hp.le
    have h₄ : (L*p).natDegree ≤ d-q+r := natDegree_mul_le_of_le hL.le hp.le
    have hn := H.degree_lt
    clear * - h₁ h₂ h₃ h₄ hf hg hn hq
    omega
  obtain ⟨h₃,h₄,h₅⟩ := moving_budget H hr hq
  have hn : n ≤ 6*Window.m n d e r ∧ 9*Window.m n d e r ≤ 12*n ∧
      e+r ≤ n ∧ d-q+r ≤ n := by
    have H' := H.budget
    clear * - H'
    unfold Window.m
    omega
  have hmp : (M*p).natDegree ≤ n := (natDegree_mul_le_of_le he.le hp.le).trans hn.2.2.1
  have hlp : (L*p).natDegree ≤ n := (natDegree_mul_le_of_le hL.le hp.le).trans hn.2.2.2
  have hfn := hf.le.trans (Nat.sub_le _ _)
  have hgn := hg.le.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hdg : (W (M*p) f).natDegree + (W (L*p) g).natDegree ≤ k*(r/2) := by
    clear * - hk hdeg
    omega
  refine movingPellet (m := Window.m n d e r) (U := r/2) (W := r/10)
    hP hv hz hy hMF hLG (hmp.trans hn.1) (hfn.trans hn.1) (hlp.trans hn.1)
    (hgn.trans hn.1) hK hn.2.1 h₄ h₃ (by clear * - hr; omega) hz hy hst he' hu hs hev hne
    hsw htU heU (by clear * - hr; omega) (Nat.div_le_div_left (by decide) (by decide))
    hdg hl hm (by clear * - h₄; omega) ?_ a b χ
  · have ha (Q : R3) (hq : Q ∈ S) : Q.Monic ∧ Irreducible Q ∧
        (Q ∣ W (M*p) f ∨ Q ∣ W (L*p) g) := by
      apply pelletSupport (A := M*p) (C := L*p) hz hy
      rw [← hu]
      exact mem_union_left _ (mem_union_left _ hq)
    have ht := pelletDegree hz hy rfl rfl (fun Q hq => (hw.left Q hq).2.2.2)
      hw.right hw.dvd₁ hw.dvd₂ ha (by clear * - hhi; omega : P.natDegree ≤ r/2) hlarge
    rw [hw.degree₁,hw.degree₂] at ht
    clear * - ht hdeg h₅
    omega

end Chowla05

/- AxisShort05 -/
/- Adapted from Task02's two-row Pellet reduction. Here the actual degree of
   the second slope is d-q and d includes both moving divisors. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
variable {n d e r k l q K : ℕ} {M L a b f g p x h : R3} {I J S : Finset R3}
    {mu : R3 → ℤ} {ψ : R3 → ℂ} {Pairs : Finset (R3 × R3)} {v : R3 × R3 → ℂ}

theorem movingPairInput {n d e r q : ℕ} {S : Finset R3} {M L p a b x h : R3}
    (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hp : Irreducible p) (hr : p.natDegree = r)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e-q)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b)) :
    IsCoprime (M*x+a) (M*p) ∧ IsCoprime (L*x+b) (L*p) ∧
    (∀ w : V3 (Window.m n d e r), (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree) ∧
    (∀ w : V3 (Window.m n d e r), (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) := by
  have hcop : IsCoprime (L*M) h := by rw [mul_comm]; exact hh
  have hdet : M*b = C (1 : ZMod 3)*L*a+h := by rw [map_one,one_mul,← hab,add_sub_cancel]
  obtain ⟨hM,hL⟩ := arrangement_coprime hcop hdet x
  rw [map_one, one_mul] at hL
  have hc {Q F : R3} (hn : ¬p ∣ W (Q*p) F) : IsCoprime F p := by
    apply IsCoprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hF
    apply hn
    unfold W
    exact dvd_sub ((dvd_mul_left p Q).mul_right _) (hF.mul_left _)
  have hs (w : V3 (Window.m n d e r)) : x+p*w.val^3 ∈ S := by
    obtain ⟨hm,hd⟩ := (hS x).mp hx
    have hlt : (p*w.val^3).degree < x.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact H.shift_degree hr (mem_degreeLT.mp w.property)
    exact (hS _).mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  obtain ⟨_,dM,_,dL⟩ := hf x hx
  refine ⟨hM.mul_right (hc h₁), hL.mul_right (hc h₂), ?_, ?_⟩
  · intro w
    obtain ⟨hm,hd,_⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dM.symm⟩
  · intro w
    obtain ⟨_,_,hm,hd⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dL.symm⟩

theorem movingShort
    (hK : Sparse.DivCap (12*n) K) (hq : q ≤ d)
    (hP : ∀ z ∈ Pairs, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧
      (z.1*z.2).natDegree = q) (hv : ∀ z ∈ Pairs, ‖v z‖ ≤ 1)
    (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d-q)
    (hi : Irreducible p) (hp : p.natDegree = r) (hsign : AxisSigns M L p)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e-q)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b))
    (hw : FiberWitness n d e r M L p (M*x+a) (L*x+b) h I J)
    (hdis : NoLargeOverlap M L a b p x (r/2))
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10)) :
    ‖∑ z ∈ basisBox (Window.m n d e r),
      row Pairs v (M*(x+p*z^3)+a) (L*(x+p*z^3)+b) *
      twist (n-d-e) mu M L a b ψ (x+p*z^3)‖ *
      3^gain (Window.m n d e r) k l ≤
        localCost k l K * (basisBox (Window.m n d e r)).card := by
  let m := Window.m n d e r
  let _ := boxFintype (Window.m n d e r)
  obtain ⟨hc,he',hf₁,hf₂⟩ := movingPairInput (q := q) H hS hx hi hp hab hh hf h₁ h₂
  have hz : W (M*p) (M*x+a) ≠ 0 := fun hz => h₁ (hz.symm ▸ dvd_zero _)
  have hy : W (L*p) (L*x+b) ≠ 0 := fun hy => h₂ (hy.symm ▸ dvd_zero _)
  have hex : ∃ (z : ℂ) (χ : AddChar (V3 m) ℂ) (c d' : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : V3 m,
      twist (n-d-e) mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val *
         pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)) := by
    rcases hsign with ⟨hm,h|h⟩ | ⟨hl',hm'⟩
    · exact pairFiber hmu _ ψ hψ₀ hψ hu hm h hc he' hz hy hf₁ hf₂
    · exact pairFiberSigned hmu _ ψ hψ₀ hψ hu hm h hc he' hz hy hf₁ hf₂
    · obtain ⟨z,χ,d',c,hz₀,hv⟩ := pairFiberSigned hmu (n-d-e) ψ hψ₀ hψ hu
        hl' hm' he' hc hy hz hf₂ hf₁
      refine ⟨z,χ,c,d',hz₀,fun w => ?_⟩
      have heq : twist (n-d-e) mu M L a b ψ (x+p*w.val^3) =
          twist (n-d-e) mu L M b a ψ (x+p*w.val^3) := by
        unfold twist
        rw [mul_right_comm]
      rw [heq, hv]
      exact congrArg (fun y => z * (χ w * y))
        (mul_comm (pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)
          (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val))
  obtain ⟨z,χ,c,d',hz₀,hval⟩ := hex
  have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← hab]; ring

  have hs := movingAxisPellet hK hq (clean_family hP (M*p) (L*p))
    (fun t ht => hv t (mem_filter.mp ht).1) hc he' H hr he hL hi hp
    (hf x hx).2.1 (hf x hx).2.2.2 hdet hz hy hw hdis hk hl hn c d' χ
  rw [basisBox_sum, basisBox_card, Nat.cast_pow, Nat.cast_ofNat]
  have hrow (w : V3 m) :
      row Pairs v (M*(x+p*w.val^3)+a) (L*(x+p*w.val^3)+b) =
        Sparse.weight (M*p) (M*x+a) (L*p) (L*x+b) (clean Pairs (M*p) (L*p)) v w.val := by
    rw [show M*(x+p*w.val^3)+a = M*x+a + M*p*w.val^3 by ring,
      show L*(x+p*w.val^3)+b = L*x+b + L*p*w.val^3 by ring]
    exact clean_row hc he' Pairs v _
  simp_rw [hrow,hval,mul_left_comm _ z]
  rw [← mul_sum, norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hz₀)
    (by positivity)).trans hs

end Chowla05

/- Slope05 -/
/- Adapted from the local Task02 proof (PoolAxis and PoolEnter).
   The degree d budgets the larger slope plus the variable divisors.
   No equality for that slope is used in the dual completion. -/
namespace Chowla05
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical

def SlopePoolGoal : Prop :=
  ∀ {n d e r : ℕ}, Window n d e r → e ≤ d → 100 ≤ r → 200*n ≤ r*r →
    ∀ (M L a b h p q : R3), M.natDegree = e → L.natDegree ≤ d →
    M ≠ 0 → L ≠ 0 → a.natDegree ≤ n-d-e+M.natDegree → M*b-L*a=h →
    p.Monic → Irreducible p → p.natDegree = r → ¬p ∣ M*L*h →
    q.Monic → q.natDegree ≤ 6*(r/1000) →
    ∀ χ : AddChar (V3 (n-d-e)) ℂ,
    (∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (Window.m n d e r) (r/1000) ∧
        x.val = q^3*v) → χ x = 1) →
    ∀ s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r),
    ‖∑ z ∈ poolRows s M L h p, dualRemainder p M L a b z χ‖ * 3^r ≤ (3:ℝ)^poolDegree n d e r

open Finset Polynomial Chowla02.Window
open scoped Classical

private theorem slopeEnter_rect {n d e r : ℕ} {S J : Finset R3} {M L a b h p q Z₀ : R3}
    (G : ∀ {k : ℕ} (F : PoolData n d e r k), ‖F.total‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r)
    (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r) (hs : 200*n ≤ r*r)
    (hm : M.natDegree = e) (hM : M ≠ 0) (ha : a.natDegree ≤ n-d-e+M.natDegree)
    (hab : M*b-L*a=h) (hp : p.Monic) (hi : Irreducible p) (hpr : p.natDegree = r)
    (hph : ¬p ∣ M*L*h) (hq : q.Monic) (hd : q.natDegree ≤ 6*(r/1000))
    (χ : AddChar (V3 (n-d-e)) ℂ)
    (hχ : ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (m n d e r) (r/1000) ∧
      x.val = q^3*v) → χ x = 1) (h₀ : Z₀ ∈ S)
    (hZ : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z))
    (hY : ∀ Y ∈ J, Y.Monic ∧ Y.natDegree = wideV d e r)
    (hpair : ∀ Z ∈ S, ∀ Y ∈ J, IsCoprime (Z*Y) (derivative (Z*Y)) ∧
      IsCoprime (Z*Y) (M*L) ∧ IsCoprime (Z*Y) (p*q) ∧
      IsCoprime (Z*Y) (W (M*L*p) h) ∧ IsCoprime Z Y)
    (hfac : ∀ Y ∈ J, ∃ V : Finset R3, Y = (∏ P ∈ V,P) ∧
      ∀ P ∈ V, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree) :
    ‖∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r := by
  choose! fac hprod hprime using hfac
  have hyu (Y : R3) (hy : Y ∈ J) :
      IsCoprime Y (p*(M*q^3)) ∧ IsCoprime Y (W (M*L*p) (M*b-L*a)) := by
    obtain ⟨_,hml,hpq,hw,_⟩ := hpair Z₀ h₀ Y hy
    have hx := hpq.of_mul_left_right
    rw [hab]
    exact ⟨hx.of_mul_right_left.mul_right (hml.of_mul_left_right.of_mul_right_left.mul_right
      hx.of_mul_right_right.pow_right), hw.of_mul_left_right⟩
  have hpm : ¬p ∣ M := fun ht => hph ((ht.mul_right L).mul_right h)
  have hpq : ¬p ∣ q := by
    intro ht
    have := natDegree_le_of_dvd ht hq.ne_zero
    omega
  have hc (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :
      IsCoprime (M*q^3) ((Z*Y)^2*(p*Y)) := by
    obtain ⟨_,hml,hpq',_⟩ := hpair Z hz Y hy
    exact poolUnit hi hpm hpq (hml.of_mul_right_left.mul_right hpq'.of_mul_right_right)
  obtain ⟨_,hj,hpj⟩ := resLength_window H hr rfl hd
  have hrep (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :=
    dualRemainder_short (hZ Z hz).1 (hY Y hy).1 (hpair Z hz Y hy).1
      (hpair Z hz Y hy).2.1.of_mul_right_left
      (hpair Z hz Y hy).2.1.of_mul_left_right.of_mul_right_right
      (hpair Z hz Y hy).2.2.1 a b χ (hpr.trans_le hpj) hj hχ
  choose! I A hinv haux hrem using hrep
  let F : PoolData n d e r (r/1000) :=
    { H := H, he := he, hr := hr, hs := hs, hk := rfl
      M := M, L := L, p := p, q := q, a := a, b := b, χ := χ
      hm := hM, hm' := hm, ha := ha, hp := hp, hp' := hpr, hq := hq, hq' := hd
      S := S, J := J, fac := fac, hZ := hZ
      hY := fun Y hy => ⟨(hY Y hy).1,(hY Y hy).2,hprod Y hy⟩
      prime := hprime, hZY := fun Z hz Y hy => (hpair Z hz Y hy).2.2.2.2
      hyu := hyu, hc := hc, I := I, A := A, inv := hinv, aux := haux }
  let R (Z Y : R3) := ∑ B ∈ resBox Z Y p q (resLength r (m n d e r) (r/1000)) χ, F.raw Z Y B
  have heq : (∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ) = F.total := by
    refine Eq.trans ?_ (poolPairs_sum (fun Z hz => (hZ Z hz).1) (fun Y hy => (hY Y hy).1) R)
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hz',hy'⟩ := poolPairs_mem.mp hz
    exact hrem z.1.val hz' z.2.val hy'
  rw [heq]
  exact G F

set_option maxHeartbeats 2000000 in
private theorem slopeEnter_rows {n d e r : ℕ} {S J : Finset R3} {M L a b h p q : R3}
    (G : ∀ {k : ℕ} (F : PoolData n d e r k), ‖F.total‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r)
    (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r) (hs : 200*n ≤ r*r)
    (hm : M.natDegree = e) (hM : M ≠ 0) (ha : a.natDegree ≤ n-d-e+M.natDegree)
    (hab : M*b-L*a=h) (hp : p.Monic) (hi : Irreducible p) (hpr : p.natDegree = r)
    (hph : ¬p ∣ M*L*h) (hq : q.Monic) (hd : q.natDegree ≤ 6*(r/1000))
    (χ : AddChar (V3 (n-d-e)) ℂ)
    (hχ : ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (m n d e r) (r/1000) ∧
      x.val = q^3*v) → χ x = 1)
    (hZ : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z))
    (hY : ∀ Y ∈ J, Y.Monic ∧ Y.natDegree = wideV d e r)
    (s : BandSplit r (wideA n d e r) (wideV d e r))
    (hu : poolPairs S J = poolRows s M L h p) :
    ‖∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r := by
  rcases S.eq_empty_or_nonempty with hS | ⟨Z₀,h₀⟩
  · have hz : poolPairs S J = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have hf := (poolPairs_mem.mp hz).1
      rw [hS] at hf
      exact notMem_empty _ hf
    rw [hz, sum_empty, norm_zero, zero_mul]
    positivity
  have hmem (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :
      (⟨Z,(hZ Z hz).1⟩,⟨Y,(hY Y hy).1⟩) ∈ poolRows s M L h p :=
    by
      rw [← hu]
      exact (poolPairs_mem (I := S) (J := J)).mpr ⟨hz,hy⟩
  have hpair (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :
      IsCoprime (Z*Y) (derivative (Z*Y)) ∧ IsCoprime (Z*Y) (M*L) ∧
      IsCoprime (Z*Y) (p*q) ∧ IsCoprime (Z*Y) (W (M*L*p) h) ∧ IsCoprime Z Y :=
    poolBasis (z := (⟨Z,(hZ Z hz).1⟩,⟨Y,(hY Y hy).1⟩))
      (M := M) (L := L) (h := h) (p := p) (q := q) s hr hi hpr hq.ne_zero hd (hmem Z hz Y hy)
  have hfac (Y : R3) (hy : Y ∈ J) : ∃ V : Finset R3, Y = (∏ P ∈ V,P) ∧
      ∀ P ∈ V, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree :=
    poolBasisY (z := (⟨Z₀,(hZ Z₀ h₀).1⟩,⟨Y,(hY Y hy).1⟩))
      (M := M) (L := L) (h := h) (p := p) s (hmem Z₀ h₀ Y hy)
  exact slopeEnter_rect (S := S) (J := J) (M := M) (L := L) (p := p) (q := q) G H he hr hs hm hM ha hab hp hi hpr hph hq hd χ hχ
    h₀ hZ hY hpair hfac

/-- Pass from the original axis sum to a rectangle with fixed inverse
functions. No choice of an inverse depends on a coefficient or a basis. -/
theorem slopeEnter (G : ∀ {n d e r k : ℕ} (F : PoolData n d e r k),
    ‖F.total‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r) : SlopePoolGoal := by
  intro n d e r H he hr hs M L a b h p q hm _ hM _ ha hab hp hi hpr hph hq hd χ hχ s
  let S := poolBand s.j₁ s.q₁ s.t₁ (poolExclude M L h p)
  let J := poolBand s.j₂ s.q₂ s.t₂ (poolExclude M L h p)
  change ‖∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ‖ * 3^r ≤
    (3 : ℝ)^poolDegree n d e r
  obtain ⟨_,hlt,hgap,hsep,_⟩ := s.ordered
  have hZ (Z : R3) (hz : Z ∈ S) :
      Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z) := by
    obtain ⟨hz',hd',hs',_⟩ := poolBand_spec (H := poolExclude M L h p) (Z := Z) (t := s.t₁) (hlt.trans hgap) hz
    exact ⟨hz',hd'.trans s.left.symm, PerfectField.separable_iff_squarefree.mpr hs'⟩
  have hY (Y : R3) (hy : Y ∈ J) : Y.Monic ∧ Y.natDegree = wideV d e r := by
    obtain ⟨hy',hd',_⟩ := poolBand_spec (H := poolExclude M L h p) (Z := Y) (t := s.t₂) (hgap.trans hsep) hy
    exact ⟨hy',hd'.trans s.right.symm⟩
  exact slopeEnter_rows (S := S) (J := J) (M := M) (L := L) (p := p) (q := q)
    (fun F => G F) H he hr hs hm hM ha hab hp hi hpr hph hq hd χ hχ hZ hY s rfl


theorem pooled : SlopePoolGoal :=
  slopeEnter (fun F => poolFinish (fun F => poolEstimate F) F)

variable {n d e r : ℕ} {M L a b h p q : R3}
theorem slopeCancel (G : SlopePoolGoal) (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hm : M.natDegree = e) (hl : L.natDegree ≤ d)
    (hsg : ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic)))
    (hM : M ≠ 0) (hL : L ≠ 0) (ha : a.natDegree ≤ n-d-e+M.natDegree)
    (hab : M*b-L*a=h) (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    PoolCancellation n d e r M L a b (poolAxes r M L h) (poolRows s M L h) := by
  intro χ hχ
  obtain ⟨q,hq,hd,hv⟩ := hχ
  obtain ⟨Q,hQ,hQd,hc⟩ := poolNormalize H hr χ hq hd hv
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := h) hsg
  apply le_of_mul_le_mul_right _ (show 0 < (3:ℝ)^r by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ ((3:ℝ)^poolDegree n d e r) ?_) ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    exact G H he hr hs M L a b h p Q hm hl hM hL ha hab (hmon p hp) hir hpr hph hQ hQd χ hc s
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

end Chowla05

/- SlopeControl05 -/
/- Adapted from Task02 WeightControl, PoolSize and PoolControl. The second
   output degree is only bounded above, as is its slope degree. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {n d e r l u j : ℕ} {M L a b h : R3}
variable {I S P Q P₁ P₂ : Finset R3} {J : Finset MonicPair3} {R : R3 → Finset MonicPair3}

theorem slopeBoxControl (H : Window n d e r)
    (hi : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hband : BandFamily J P₁ P₂ j) (c : R3 → MonicPair3 → ℂ)
    (hM : M ≠ 0) (hL : L ≠ 0) (hm : M.natDegree = e) (hl : L.natDegree ≤ d)
    (hab : M*b = L*a+h)
    (hbox : ∀ x ∈ S, Monic (M*x+a) ∧ (M*x+a).natDegree = n-d ∧
      Monic (L*x+b) ∧ (L*x+b).natDegree ≤ n-e)
    (hgood : ∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 →
      (¬ z.1.val ∣ W (p * (M * L)) h) ∧ (¬ z.2.val ∣ W (p * (M * L)) h))
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ p ∈ I, ∀ z ∈ J, ‖c p z‖ * (3 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B) :
    BoxControl n r S I M L a b (pairMixture J c) ((2 : ℝ)^((2*n+2*r)/j) * B) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx p hp
    obtain ⟨_, hf, _, hg⟩ := hbox x hx
    have hdet : M*(L*x+b) - L*(M*x+a) = h := by rw [mul_add, hab]; ring
    apply active_pair_bound hdet hband c (hgood p hp) hB (hc p hp)
    have hF := W_natDegree_le (M*p) (M*x+a)
    have hG := W_natDegree_le (L*p) (L*x+b)
    have hmp := natDegree_mul_le_of_le hm.le (hi p hp).2.2.le
    have hlp := natDegree_mul_le_of_le hl (hi p hp).2.2.le
    have hde := H.degree_lt
    omega
  · intro x hx
    obtain ⟨hF, hf, hG, hg⟩ := hbox x hx
    apply badAxes_union_full_card H.pos (mul_ne_zero hM hF.ne_zero)
      (mul_ne_zero hL hG.ne_zero) _ hi
    rw [natDegree_mul hM hF.ne_zero, natDegree_mul hL hG.ne_zero]
    have := H.degree_lt
    omega

theorem slopeSize_row (H : Window n d e r) (hr : 100 ≤ r)
    (hl : 2*n+2*r ≤ l*(r/10)) (hb : 100*(n+1)*n ≤ 3^(r/10))
    (hm : M ≠ 0) (hL : L ≠ 0) (he : M.natDegree = e) (hd : L.natDegree ≤ d)
    (hh' : h.natDegree ≤ n)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (p : R3) (hp : p ∈ poolAxes r M L h) :
    3^poolDegree n d e r ≤ (poolPrice n)^l * (poolRows s M L h p).card := by
  obtain ⟨hp₀,hpc⟩ := mem_filter.mp hp
  obtain ⟨_,hi,hpr⟩ := primePool3_spec r p hp₀
  have hdet := axis_det_ne_zero (M := M) (L := L) (h := h) hi (hi.coprime_iff_not_dvd.mp hpc)
  have hne : poolExclude M L h p ≠ 0 := mul_ne_zero hdet (mul_ne_zero hm hL)
  have hwindow := H.budget
  have hu : (poolExclude M L h p).natDegree ≤ 10*n := by
    unfold poolExclude
    apply natDegree_mul_le.trans
    have h₁ := axis_det_degree p M L h
    have h₂ : (M*L).natDegree ≤ M.natDegree + L.natDegree := natDegree_mul_le
    omega
  obtain ⟨hc,ht⟩ := poolSize_counts H hr hl s
  obtain ⟨hj,hstep,hgap,hsep,hq⟩ := s.ordered
  have hj₁ := hstep.trans hgap
  have hj₂ := hgap.trans hsep
  have h₁ := poolBand_lower (t := s.t₁) (by omega) hj₁ (by omega) (by omega) hne hu
    (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h₂ := poolBand_lower (t := s.t₂) (by omega) hj₂ (by omega) (by omega) hne hu
    (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hprod := Nat.mul_le_mul h₁ h₂
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add] at hprod
  have hw : poolDegree n d e r = s.t₁*s.j₁+s.q₁+(s.t₂*s.j₂+s.q₂) :=
    congrArg₂ Nat.add s.left s.right
  rw [hw, poolRows, poolPairs_card
    (fun _ hz => (poolBand_spec hj₁ hz).1) (fun _ hz => (poolBand_spec hj₂ hz).1)]
  exact hprod.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poolPrice_pos n) (by omega)))

theorem slopeSize (H : Window n d e r) (hr : 100 ≤ r) (hl : 2*n+2*r ≤ l*(r/10))
    (hb : 100*(n+1)*n ≤ 3^(r/10)) (hcost : 2^l*(poolPrice n)^(l+1) ≤ 3^u)
    (hm : M ≠ 0) (hL : L ≠ 0) (hh : h ≠ 0) (he : M.natDegree = e)
    (hd : L.natDegree ≤ d) (hh' : h.natDegree ≤ n)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    2^((2*n+2*r)/(r/10))*3^(r+poolDegree n d e r) ≤
      3^u*poolTotal (poolAxes r M L h) (poolRows s M L h) := by
  let I := poolAxes r M L h
  let R := poolRows s M L h
  have hwindow := H.budget
  have hrn : r ≤ n := by omega
  have hne := mul_ne_zero (mul_ne_zero hm hL) hh
  have hu : (M*L*h).natDegree ≤ 10*n := by
    rw [natDegree_mul (mul_ne_zero hm hL) hh, natDegree_mul hm hL]
    omega
  have hs : 100*(n+1)*r ≤ 3^r :=
    (Nat.mul_le_mul_left _ hrn).trans (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hax : 3^r ≤ poolPrice n * I.card := by
    refine (poolAxes_count H.pos hne hu hs).trans (Nat.mul_le_mul_right _ ?_)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (hrn.trans (Nat.le_succ n))) (by omega)
  have hsum : I.card * 3^poolDegree n d e r ≤ poolPrice n ^ l * poolTotal I R := by
    have hrow := sum_le_sum (s := I) (slopeSize_row H hr hl hb hm hL he hd hh' s)
    rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at hrow
    exact hrow
  have htotal : 3^(r+poolDegree n d e r) ≤ poolPrice n ^ (l+1) * poolTotal I R := by
    rw [pow_add,pow_succ']
    refine (Nat.mul_le_mul_right _ hax).trans ?_
    rw [mul_assoc, mul_assoc (poolPrice n)]
    exact Nat.mul_le_mul_left _ hsum
  have hdiv : (2*n+2*r)/(r/10) ≤ l :=
    (Nat.mul_le_mul_right_iff (by omega : 0 < r/10)).mp ((Nat.div_mul_le_self _ _).trans hl)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdiv) htotal).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hcost

theorem slopeControl (H : Window n d e r)
    (he : M.natDegree = e) (hL : L.natDegree ≤ d) (hm : M ≠ 0) (hl : L ≠ 0)
    (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree ≤ n-e)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hmon : ∀ p ∈ I, p.Monic) (hI : I.card ≤ 3^r)
    (hd : BandFamily (I.biUnion R) P Q j)
    (hs : ∀ p ∈ I, ∀ z ∈ R p, ShortBands n d e r M L p h z ∧
      ¬z.1.val ∣ W (p*(M*L)) h ∧ ¬z.2.val ∣ W (p*(M*L)) h)
    (hsize : 2^((2*n+2*r)/j)*3^(r+poolDegree n d e r) ≤ 3^u*poolTotal I R)
    (hu : PoolCancellation n d e r M L a b I R) :
    JointData n d e r u M L a b h S := by
  let T := poolTotal I R
  let D := poolDegree n d e r
  let B := (T:ℝ)⁻¹ * (3:ℝ)^D
  let A := (2:ℝ)^((2*n+2*r)/j)*B
  have ht : 0 < T := by
    by_contra! h
    have heq : poolTotal I R = 0 := Nat.eq_zero_of_le_zero h
    rw [heq,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (by positivity)
  have hs' (p : R3) (hp : p ∈ I) (z : MonicPair3) (hc : poolCoef I R p z ≠ 0) :=
    hs p hp z (poolCoef_mem hc)
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : BoxControl n r S I M L a b (pairMixture (I.biUnion R) (poolCoef I R)) A := by
    apply slopeBoxControl H (fun p hp => ⟨hmon p hp,(hi p hp).1,(hi p hp).2.1⟩)
      hd (poolCoef I R) hm hl he hL (sub_eq_iff_eq_add'.mp hab) hf
      (fun p hp z _ hz => (hs' p hp z hz).2) hb
    intro p hp z _
    by_cases hz : poolCoef I R p z = 0
    · rw [hz,norm_zero,zero_mul]
      exact hb
    obtain ⟨_,_,_,_,_,_,hz₁,hz₂,_⟩ := (hs' p hp z hz).1
    rw [hz₁,hz₂]
    exact mul_le_mul_of_nonneg_right (poolCoef_norm I R p z) (by positivity)
  have hA : A*3^r ≤ 3^u := by
    have hx : (2:ℝ)^((2*n+2*r)/j)*3^(r+D) ≤ 3^u*T := by exact_mod_cast hsize
    have ht' : 0 < (T:ℝ) := by positivity
    unfold A B
    rw [show (2:ℝ)^((2*n+2*r)/j)*((T:ℝ)⁻¹*3^D)*3^r =
        ((2:ℝ)^((2*n+2*r)/j)*3^(r+D)) / T by rw [pow_add,div_eq_mul_inv]; ring]
    exact (div_le_iff₀ ht').mpr hx
  have hB : B*3^r ≤ 3^u := by
    refine le_trans ?_ hA
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (by positivity)
  refine ⟨I,I.biUnion R,poolCoef I R,A,B,hi,hmon,hI,
    fun p hp z _ hz => (hs' p hp z hz).1,hw,poolCoef_sum I R ht.ne',hA,hb,hB,?_⟩
  intro χ hχ
  rw [poolCoef_expand I R (fun p z => dualRemainder p M L a b z χ),
    norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hu χ hχ) (by positivity)

end Chowla05

/- SlopeSupply05 -/
/- Adapted from the Task02 JointSupply and PoolActual construction. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

def SlopeSupply : Prop :=
  ∀ k l : ℕ, 0 < k → 0 < l → ∃ n₀ : ℕ, ∀ {n d e r : ℕ},
    n₀ ≤ n → Window n d e r → e ≤ d → 100 ≤ r → 200*n ≤ r*r →
    2*n + 2*r ≤ k*(r/2) → 2*n+2*r ≤ l*(r/10) →
    ∀ (S : Finset R3) (M L a b h : R3),
    (∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) →
    M.natDegree = e → L.natDegree ≤ d →
    ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic)) →
    IsCoprime M L → h ≠ 0 → IsCoprime (M*L) h → M*b-L*a=h →
    (∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree ≤ n-e) →
    JointData n d e r (n/mainDen k l) M L a b h S

theorem slopeSupply : SlopeSupply := by
  intro k l _ hl
  obtain ⟨n₀,hg⟩ := poolGrowth k l
  refine ⟨n₀,?_⟩
  intro n d e r hn H he hr hs hk hlen S M L a b h hS hm hd hsg _ hh _ hab hf
  obtain ⟨hcost,hbudget⟩ := hg n hn
  have hsmall := (mainGain H hk hl rfl).2
  have hb := hbudget.trans (Nat.pow_le_pow_right (by decide)
    (show n/mainDen k l ≤ r/10 by omega))
  have hM : M ≠ 0 := by
    rcases hsg with ⟨h₁,_⟩|⟨_,h₁⟩
    · exact h₁.ne_zero
    exact neg_ne_zero.mp h₁.ne_zero
  have hL : L ≠ 0 := by
    rcases hsg with ⟨_,h₁|h₁⟩|⟨h₁,_⟩
    · exact h₁.ne_zero
    · exact neg_ne_zero.mp h₁.ne_zero
    exact h₁.ne_zero
  let x := (X : R3)^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hh' : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le hm.le (hf x hx).2.2.2).trans (by omega)
    · exact (natDegree_mul_le_of_le hd (hf x hx).2.1.le).trans (by omega)
  have ha : a.natDegree ≤ n-d-e+M.natDegree := by
    have hx' : x.natDegree = n-d-e := natDegree_X_pow _
    have := H.degree_lt
    rw [show a = M*x+a-M*x by ring]
    exact (natDegree_sub_le _ _).trans (max_le ((hf x hx).2.1.le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  let s := H.wideSplit hr
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := h) hsg
  exact slopeControl H hm hd hM hL hab hf hi hmon hcard
    (poolFamily s hr _ M L h) (fun _ _ _ hz => (poolRows_support s hz).2)
    (slopeSize H hr hlen hb hcost hM hL hh hm hd hh' s)
    (slopeCancel pooled H he hr hs hm hd hsg hM hL ha hab s)

end Chowla05

/- Cover05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
variable {n d e r u : ℕ} {M L a b h : R3} {S : Finset R3}

def GoodFiber (n d e r : ℕ) (M L a b h p x : R3) : Prop :=
  ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
  ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y

/-- The distribution and size of the weights are independent of the summand.
Here n and d are the enlarged degree budgets used by the two witness groups. -/
structure Cover (n d e r u : ℕ) (M L a b h : R3) (S : Finset R3) where
  I : Finset R3
  ρ : R3 → R3 → R3 → ℂ
  A : ℝ
  ha : 0 ≤ A
  hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h
  hA : (I.card:ℝ) * A ≤ 3^u
  hw : ∀ p ∈ I, ∀ x ∈ S, ‖weight M L a b ρ p x‖ ≤ A
  hs : ∀ p ∈ I, ∀ x ∈ S, weight M L a b ρ p x ≠ 0 → GoodFiber n d e r M L a b h p x
  herr : ∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤
    (S.card : ℝ) * (((3:ℝ)^u)⁻¹)^2

theorem cover_exists (H : Window n d e r) (hr : 100 ≤ r) (hsmall : 10000*u ≤ r)
    (hu : 1 ≤ u) (hdiv : 2*n/r ≤ 3^u)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hd : JointData n d e r u M L a b h S) : Nonempty (Cover n d e r u M L a b h S) := by
  let _ := boxFintype (n-d-e)
  obtain ⟨I,J,c,A,α,hi,hmon,hI,hs,wc,hc,hA,hal,hα,hdual⟩ := hd
  have heng := axisEnergy H.pos (t := r/1000) (u := u) (v := u)
    (by omega) (by omega) hI hdiv wc.nonneg hal hA hα
  have hi' (p : R3) (hp : p ∈ I) := And.intro (hmon p hp) (hi p hp).2.1
  have hdg (p : R3) (hp : p ∈ I) (z : R3) (hz : z.degree < Window.m n d e r) :
      (p*z^3).degree < ↑(n-d-e) := H.shift_degree (hi p hp).2.1 hz
  obtain ⟨_, _, hn, hv, _, _⟩ := H.rounding
  have hb := H.budget
  have hm : r - 6*(r/1000) - 3 ≤ 3 * Window.m n d e r := by omega
  refine ⟨⟨I,goodWeight (pairMixture J c),A,wc.nonneg,hi,?_,?_,?_,?_⟩⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hI : (I.card:ℝ) ≤ 3^r) wc.nonneg).trans hA
  · exact fun p hp x hx => (goodWeight_le _ _ _ _).trans (wc.amp x hx p hp)
  · exact fun p hp _ _ hw => supportShort (hs p hp) hw
  · refine cover_from_local_frequency_bounds (by omega : 6*(r/1000)+3 ≤ r)
      hm hn hv hS I hi' hdg M L a b _ ?_ wc.energy heng
    exact fun χ hχ => mixture_truncate I J c hc M L a b _ χ (hdual χ hχ) (wc.loss hS)


theorem Cover.apply_bound (C : Cover n d e r u M L a b h S)
    (H : Window n d e r) (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (f : R3 → ℂ) {B δ : ℝ} (hB : 0 < B) (hf : ∀ x ∈ S, ‖f x‖ ≤ B)
    (hlocal : ∑ p ∈ C.I, ∑ x ∈ S, ‖weight M L a b C.ρ p x‖ *
      ‖∑ z ∈ basisBox (Window.m n d e r), f (x+p*z^3)‖ ≤
      ((basisBox (Window.m n d e r)).card : ℝ) * (S.card * δ)) :
    ‖((3:ℂ)^(n-d-e))⁻¹ * ∑ x ∈ S, f x‖ ≤ B * ((3:ℝ)^u)⁻¹ + δ := by
  let Z := basisBox (Window.m n d e r)
  have hZ : Z.Nonempty := card_pos.mp (by unfold Z; rw [basisBox_card]; positivity)
  have ht := axis_transfer S C.I Z (fun p z x => x+p*z^3) (weight M L a b C.ρ)
    (fun x => f x / (B:ℂ)) (ε := ((3:ℝ)^u)⁻¹) (δ := δ/B) hZ (by positivity)
  have hf' (x : R3) (hx : x ∈ S) : ‖f x / (B:ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB, div_le_one hB]
    exact hf x hx
  have hz : ∀ p ∈ C.I, ∀ z ∈ Z, (p*z^3).degree < ↑(n-d-e) :=
    fun p hp z h => H.shift_degree (C.hi p hp).2.1 ((basisBox_mem _ _).mp h)
  have hi (p : R3) (_ : p ∈ C.I) (z : R3) (_ : z ∈ Z) (x : R3) (_ : x ∈ S) :
      weight M L a b C.ρ p (x+p*z^3) = weight M L a b C.ρ p x := by
    obtain ⟨h₁,h₂⟩ := W_pair_shift M L x a b p z
    simp only [weight, h₁,h₂]
  specialize ht hf' (fun p hp z hz' => monic_translate hS _ (hz p hp z hz')) hi C.herr
  have divsum (s : Finset R3) (g : R3 → ℂ) :
      ‖∑ x ∈ s, g x / (B:ℂ)‖ = ‖∑ x ∈ s, g x‖ / B := by
    simp only [div_eq_mul_inv, ← sum_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hB]
  have hl : ‖∑ x ∈ S, f x / (B:ℂ)‖ ≤ (S.card:ℝ) * (((3:ℝ)^u)⁻¹ + δ / B) := by
    apply ht
    simp only [divsum]
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hlocal (inv_nonneg.mpr hB.le)
  rw [divsum] at hl
  refine normalize_box hS ((div_le_iff₀ hB).mp hl |>.trans_eq ?_)
  field_simp

end Chowla05

/- Weighted05 -/
/- The bounded moving weight is charged on large shared prime exceptions.
   The unexceptional estimate already contains its own divisor losses.
   Based on the local Task02 ShortTransfer and AxisWeighted lemmas. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

theorem transferWithLoss {X : Type} (I : Finset X) (S : Finset R3)
    (bad : X → Finset R3) (f g : X → R3 → ℂ) {A B C L R : ℝ} {u : ℕ}
    (hR : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hf : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A) (hg : ∀ p ∈ I, ∀ x ∈ S, ‖g p x‖ ≤ B*R)
    (he : ∀ p ∈ I, ((bad p).card:ℝ)*3^u ≤ L*S.card)
    (hs : ∀ p ∈ I, ∀ x ∈ S, x ∉ bad p → f p x ≠ 0 → ‖g p x‖*3^u ≤ C*B) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖*‖g p x‖)*3^u ≤ B*(S.card*(I.card*A*(C+L*R))) := by
  have hrow (p : X) (hp : p ∈ I) :
      (∑ x ∈ S, ‖f p x‖*‖g p x‖)*3^u ≤ B*(S.card*(A*(C+L*R))) := by
    have hpoint (x : R3) (hx : x ∈ S) :
        ‖f p x‖*‖g p x‖*3^u ≤ A*(C*B) + (if x ∈ bad p then A*(B*R)*3^u else 0) := by
      by_cases h : x ∈ bad p
      · rw [ite_eq_left h]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (hf p hp x hx) (hg p hp x hx) (norm_nonneg _) ha)
          (by positivity)).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right h, add_zero, mul_assoc]
        by_cases hz : f p x = 0
        · rw [hz, norm_zero, zero_mul]
          positivity
        exact mul_le_mul (hf p hp x hx) (hs p hp x hx h hz) (by positivity) ha
    let T := S.filter fun x => x ∈ bad p
    have hsub : T ⊆ bad p := fun _ hx => (mem_filter.mp hx).2
    have hcost : (T.card:ℝ)*3^u ≤ L*S.card :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
        (by positivity)).trans (he p hp)
    rw [sum_mul]
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    calc
      _ = S.card*(A*(C*B)) + ((T.card:ℝ)*3^u)*(A*(B*R)) := by unfold T; ring
      _ ≤ S.card*(A*(C*B)) + (L*S.card)*(A*(B*R)) := by
        exact add_le_add le_rfl (mul_le_mul hcost le_rfl (mul_nonneg ha (mul_nonneg hb hR))
          (mul_nonneg hl (Nat.cast_nonneg _)))
      _ = _ := by ring
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ hrow).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

variable {n d e q r k l K u : ℕ} {M L a b h : R3} {S : Finset R3}
    {mu : R3 → ℤ} {ψ : R3 → ℂ} {Pairs : Finset (R3 × R3)} {v : R3 × R3 → ℂ}

noncomputable def weightedTwist (N : ℕ) (M L a b : R3) (mu : R3 → ℤ) (ψ : R3 → ℂ)
    (Pairs : Finset (R3 × R3)) (v : R3 × R3 → ℂ) (x : R3) : ℂ :=
  row Pairs v (M*x+a) (L*x+b) * twist N mu M L a b ψ x

theorem weighted_bound (hK : Sparse.DivCap (12*n) K) (hmu : IsMobius3 mu)
    (hv : ∀ z ∈ Pairs, ‖v z‖ ≤ 1) (hu : ∀ x, ‖ψ x‖ = 1)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e-q)
    (x : R3) (hx : x ∈ S) :
    ‖weightedTwist (n-d-e) M L a b mu ψ Pairs v x‖ ≤ (K:ℝ)^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf x hx
  rw [weightedTwist, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (twist_bound hmu hu _)).trans
    (row_bound hK h₁.ne_zero h₃.ne_zero (by omega) (by omega) hv)

theorem weighted_translate (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    {p : R3} (hp : p.natDegree = r)
    {x : R3} (hx : x ∈ S) {R : ℝ}
    (f : R3 → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ R) :
    ‖∑ z ∈ basisBox (Window.m n d e r), f (x+p*z^3)‖ ≤
      (basisBox (Window.m n d e r)).card * R := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro z hz
  obtain ⟨hm,hd⟩ := (hS x).mp hx
  have ht : (p*z^3).degree < x.degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact H.shift_degree hp ((basisBox_mem _ _).mp hz)
  exact hf _ ((hS _).mpr ⟨hm.add_of_left ht,(natDegree_add_eq_left_of_degree_lt ht).trans hd⟩)


theorem movingDetDegree {p : R3} (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (he : M.natDegree = e) (hL : L.natDegree = d-q)
    (hp : p.natDegree = r) (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e-q) :
    (W (p*(M*L)) h).natDegree ≤ 2*n+2*r := by
  let x := (X : R3)^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hn : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le he.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hL.le (hf x hx).2.1.le).trans (by omega)
  have := H.degree_lt
  exact (axis_det_degree p M L h).trans (by omega)

/-- Transfer the original additive twists on all axes. The weight may be
complex, provided its nonzero support has the stated witnesses. -/
theorem movingWeighted
    (C : Cover n d e r u M L a b h S)
    (hK : Sparse.DivCap (12*n) K) (hq : q ≤ d)
    (hP : ∀ z ∈ Pairs, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧
      (z.1*z.2).natDegree = q) (hv : ∀ z ∈ Pairs, ‖v z‖ ≤ 1)
    (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d-q)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e-q)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hsmall : 3*u ≤ r/2) (hgain : 3*u ≤ gain (Window.m n d e r) k l) :
    (∑ p ∈ C.I, ∑ x ∈ S, ‖weight M L a b C.ρ p x‖ *
      ‖∑ z ∈ basisBox (Window.m n d e r),
        weightedTwist (n-d-e) M L a b mu ψ Pairs v (x+p*z^3)‖) * 3^(3*u) ≤
    (basisBox (Window.m n d e r)).card *
      (S.card*(C.I.card*C.A*(localCost k l K+k*(K:ℝ)^2))) := by
  let bad (p : R3) := S.filter fun x =>
    W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧ ¬NoLargeOverlap M L a b p x (r/2)
  have hcost : 0 ≤ localCost k l K := add_nonneg (Sparse.fixedConstant_pos l (k+1)).le (by positivity)
  refine transferWithLoss C.I S bad (weight M L a b C.ρ)
    (fun p x => ∑ z ∈ basisBox (Window.m n d e r),
      weightedTwist (n-d-e) M L a b mu ψ Pairs v (x+p*z^3))
    (sq_nonneg (K:ℝ)) C.ha (by positivity) hcost (by positivity) C.hw
    (fun p hp x hx => weighted_translate H hS (C.hi p hp).2.1 hx _
      (weighted_bound hK hmu hv hu hf)) ?_ ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := C.hi p hp
    have hb := H.budget
    have hd := sharedUnion S hS hab (by omega : p.natDegree + 3*(r/2) ≤ n-d-e)
      (axis_det_ne_zero hir hph)
    have hc : (W (p*(M*L)) h).natDegree/(r/2+1) ≤ k := by
      have h₀ := (movingDetDegree H hS he hL hpr hab hf).trans hk
      have h₁ := Nat.div_le_div_right (c := r/2+1) (h₀.trans (Nat.mul_le_mul_left k
        (show r/2 ≤ r/2+1 by omega)))
      rwa [Nat.mul_div_cancel _ (by omega : 0 < r/2+1)] at h₁
    have hbound : (bad p).card*3^(3*u) ≤ k*S.card :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsmall)).trans
        (hd.trans (Nat.mul_le_mul_right _ hc))
    exact_mod_cast hbound
  · intro p hp x hx hbad hfx
    obtain ⟨hir,hpr,hmp,_⟩ := C.hi p hp
    obtain ⟨h₁,h₂,Z,Y,hw'⟩ := C.hs p hp x hx hfx
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hgain)
      (norm_nonneg _)).trans ?_
    apply movingShort hK hq hP hv H hr hS hx hmu hψ₀ hψ hu he hL hir hpr hmp hab hh hf
      h₁ h₂ hw' _ hk hl hn
    by_contra hno
    exact hbad (mem_filter.mpr ⟨hx,fun hz => h₁ (hz.symm ▸ dvd_zero _),
      fun hy => h₂ (hy.symm ▸ dvd_zero _), hno⟩)

end Chowla05

/- AffineTail05 -/
/-! A monic polynomial is decomposed into its full repeated prime powers
and its squarefree, coprime complementary factor. -/
namespace Chowla05
open Chowla02 Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

def Powerful05 (a : R3) : Prop :=
  ∀ P : R3, P.Monic → Irreducible P → P ∣ a → P ^ 2 ∣ a

structure Tail05 (f a F : R3) : Prop where
  ha : a.Monic
  hF : F.Monic
  eq : f = a * F
  powerful : Powerful05 a
  sq : Squarefree F
  cop : IsCoprime a F

variable {f a F b G P : R3} {n k : ℕ}

theorem Powerful05.dvd_square (ha : Powerful05 a) (hp : Irreducible P) (hd : P ∣ a) :
    P ^ 2 ∣ a := by
  have h := associated_normalize P
  exact h.pow_pow.dvd.trans (ha (normalize P) (monic_normalize hp.ne_zero)
    (h.irreducible hp) (h.dvd'.trans hd))

theorem tail05_count_iff (ha : a.Monic) (hm : P.Monic) (hi : Irreducible P) :
    P ^ 2 ∣ a ↔ 2 ≤ (normalizedFactors a).count P := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hi.ne_zero) ha.ne_zero,
    hi.normalizedFactors_pow, hm.normalize_eq_self, Multiset.le_count_iff_replicate_le]

theorem tail05_prod (hf : f.Monic) {S : Multiset R3} (hS : S ≤ normalizedFactors f) :
    S.prod.Monic ∧ normalizedFactors S.prod = S := by
  have hp (P : R3) (hP : P ∈ S) : Irreducible P ∧ P.Monic ∧ P ∣ f :=
    (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.subset_of_le hS hP)
  constructor
  · simpa only [Multiset.map_id] using monic_multiset_prod_of_monic S id
      (fun P hP => (hp P hP).2.1)
  · rw [normalizedFactors_prod_eq S (fun P hP => (hp P hP).1)]
    exact (Multiset.map_congr (g := id) rfl (fun P hP =>
      (hp P hP).2.1.normalize_eq_self)).trans (Multiset.map_id S)

theorem tail05_exists (hf : f.Monic) : ∃ a F, Tail05 f a F := by
  let L := normalizedFactors f
  let A := L.filter (fun P => 2 ≤ L.count P)
  let B := L.filter (fun P => ¬ 2 ≤ L.count P)
  obtain ⟨ha, hA⟩ : A.prod.Monic ∧ normalizedFactors A.prod = A :=
    tail05_prod hf (Multiset.filter_le _ _)
  obtain ⟨hF, hB⟩ : B.prod.Monic ∧ normalizedFactors B.prod = B :=
    tail05_prod hf (Multiset.filter_le _ _)
  refine ⟨A.prod, B.prod, ha, hF, ?_, ?_, ?_, ?_⟩
  · have heq : A + B = normalizedFactors f := Multiset.filter_add_not _ _
    rw [← Multiset.prod_add, heq, prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
  · intro P hm hi hd
    have hP := (Polynomial.mem_normalizedFactors_iff ha.ne_zero).mpr ⟨hi, hm, hd⟩
    rw [hA] at hP
    have h2 : 2 ≤ L.count P := (Multiset.mem_filter.mp hP).2
    rw [tail05_count_iff ha hm hi, hA]
    unfold A
    rw [Multiset.count_filter, ite_eq_left h2]
    exact h2
  · rw [squarefree_iff_nodup_normalizedFactors hF.ne_zero, hB, Multiset.nodup_iff_count_le_one]
    intro P
    unfold B
    rw [Multiset.count_filter]
    split <;> omega
  · refine isCoprime_of_irreducible_dvd (fun h => ha.ne_zero h.1) ?_
    intro Q hQ hd₁ hd₂
    obtain ⟨P, hm, hi, hd⟩ := exists_monic_irreducible_factor Q hQ.not_isUnit
    have h₁ := (Polynomial.mem_normalizedFactors_iff ha.ne_zero).mpr ⟨hi, hm, hd.trans hd₁⟩
    have h₂ := (Polynomial.mem_normalizedFactors_iff hF.ne_zero).mpr ⟨hi, hm, hd.trans hd₂⟩
    rw [hA] at h₁
    rw [hB] at h₂
    exact (Multiset.mem_filter.mp h₂).2 (Multiset.mem_filter.mp h₁).2

theorem Tail05.count (h : Tail05 f a F) (P : R3) :
    (normalizedFactors a).count P =
      if 2 ≤ (normalizedFactors f).count P then (normalizedFactors f).count P else 0 := by
  rw [h.eq, normalizedFactors_mul h.ha.ne_zero h.hF.ne_zero, Multiset.count_add]
  by_cases hP : P ∈ normalizedFactors a
  · obtain ⟨hi, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff h.ha.ne_zero).mp hP
    have h₂ := (tail05_count_iff h.ha hm hi).mp (h.powerful P hm hi hd)
    have hn : P ∉ normalizedFactors F := fun hp => hi.not_isUnit
      (h.cop.isUnit_of_dvd' hd ((Polynomial.mem_normalizedFactors_iff h.hF.ne_zero).mp hp).2.2)
    rw [Multiset.count_eq_zero_of_notMem hn, add_zero, ite_eq_left h₂]
  · have hb := Multiset.nodup_iff_count_le_one.mp
      ((squarefree_iff_nodup_normalizedFactors h.hF.ne_zero).mp h.sq) P
    rw [Multiset.count_eq_zero_of_notMem hP, zero_add, ite_eq_right (by omega)]

theorem Tail05.unique (h : Tail05 f a F) (h' : Tail05 f b G) : a = b ∧ F = G := by
  have heq : normalizedFactors a = normalizedFactors b := by
    ext P
    rw [h.count P, h'.count P]
  have hab : a = b := divCode_injective (Prod.ext (h.ha.leadingCoeff.trans
    h'.ha.leadingCoeff.symm) heq)
  exact ⟨hab, mul_left_cancel₀ h.ha.ne_zero (by rw [← h.eq, h'.eq, hab])⟩


theorem tail05_existsUnique (hf : f.Monic) : ∃! p : R3 × R3, Tail05 f p.1 p.2 := by
  obtain ⟨a,F,h⟩ := tail05_exists hf
  exact ⟨(a,F), h, fun _ h' => Prod.ext (h'.unique h).1 (h'.unique h).2⟩

/-- For each prime, take half the multiplicity rounded down. -/
theorem tail05_half (ha : a.Monic) : ∃ b : R3, b.Monic ∧
    ∀ P, (normalizedFactors b).count P = (normalizedFactors a).count P / 2 := by
  let L := normalizedFactors a
  let S := L.toFinset.val.bind (fun Q => Multiset.replicate (L.count Q / 2) Q)
  have hc (P : R3) : S.count P = L.count P / 2 := by
    unfold S
    rw [Multiset.count_bind]
    change (∑ Q ∈ L.toFinset, (Multiset.replicate (L.count Q / 2) Q).count P) = _
    simp_rw [Multiset.count_replicate]
    rw [sum_ite_eq']
    by_cases hp : P ∈ L
    · rw [ite_eq_left (Multiset.mem_toFinset.mpr hp)]
    · rw [ite_eq_right (fun h => hp (Multiset.mem_toFinset.mp h)),
        Multiset.count_eq_zero_of_notMem hp]
      rfl
  have hs : S ≤ L := Multiset.le_iff_count.mpr fun P => by rw [hc]; omega
  obtain ⟨hm, heq⟩ := tail05_prod ha hs
  exact ⟨S.prod, hm, fun P => by rw [heq]; exact hc P⟩

/-- With multiplicities one excluded, the integer parts of the half
multiplicities are at least a third of the original ones. -/
theorem Powerful05.sandwich (h : Powerful05 a) (ha : a.Monic) :
    ∃ b : R3, b.Monic ∧ b ^ 2 ∣ a ∧ a ∣ b ^ 3 := by
  obtain ⟨b, hb, hc⟩ := tail05_half ha
  refine ⟨b, hb, ?_, ?_⟩
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hb.ne_zero) ha.ne_zero,
      normalizedFactors_pow, Multiset.le_iff_count]
    intro P
    rw [Multiset.count_nsmul, hc]
    omega
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors ha.ne_zero (pow_ne_zero _ hb.ne_zero),
      normalizedFactors_pow, Multiset.le_iff_count]
    intro P
    rw [Multiset.count_nsmul, hc]
    by_cases hp : P ∈ normalizedFactors a
    · obtain ⟨hi, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff ha.ne_zero).mp hp
      have h₂ := (tail05_count_iff ha hm hi).mp (h P hm hi hd)
      omega
    · rw [Multiset.count_eq_zero_of_notMem hp]

theorem Tail05.square (h : Tail05 f a F) (hk : 3 * k ≤ a.natDegree) :
    ∃ b : R3, b.Monic ∧ k ≤ b.natDegree ∧ b ^ 2 ∣ f := by
  obtain ⟨b, hb, h₂, h₃⟩ := h.powerful.sandwich h.ha
  have hd := natDegree_le_of_dvd h₃ (pow_ne_zero _ hb.ne_zero)
  rw [hb.natDegree_pow] at hd
  exact ⟨b, hb, by omega, h₂.trans ⟨F, h.eq⟩⟩


/-- Count the exceptions by the degree of a monic square divisor.
At degree j the possible pairs consist of a root of degree j and
a monic quotient of degree n - 2j. No uniqueness of that root is used. -/
theorem tail05_square_card (n k : ℕ) (S : Finset R3)
    (hS : ∀ f ∈ S, f.Monic ∧ f.natDegree = n ∧
      ∃ b : R3, b.Monic ∧ k ≤ b.natDegree ∧ b ^ 2 ∣ f) :
    S.card ≤ (n + 1) * 3 ^ (n - k) := by
  choose B hB using affine05_box
  let J := (range (n + 1)).filter (fun j => k ≤ j ∧ 2 * j ≤ n)
  let T (j : ℕ) := ((B j) ×ˢ (B (n - 2 * j))).image (fun p => p.1 ^ 2 * p.2)
  have hsub : S ⊆ J.biUnion T := by
    intro f hf
    obtain ⟨hm, hd, b, hb, hk, u, rfl⟩ := hS f hf
    have hu := (hb.pow 2).of_mul_monic_left hm
    rw [(hb.pow 2).natDegree_mul hu, hb.natDegree_pow] at hd
    refine mem_biUnion.mpr ⟨b.natDegree, mem_filter.mpr ⟨mem_range.mpr (by omega), hk,
      by omega⟩, ?_⟩
    exact mem_image.mpr ⟨(b,u), mem_product.mpr ⟨(hB _ _).mpr ⟨hb,rfl⟩,
      (hB _ _).mpr ⟨hu,show u.natDegree = n - 2 * b.natDegree by omega⟩⟩, rfl⟩
  have hbound (j : ℕ) (hj : j ∈ J) : (T j).card ≤ 3 ^ (n - k) := by
    obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp hj
    unfold T
    refine card_image_le.trans ?_
    rw [card_product, monicBoxCard (hB j), monicBoxCard (hB (n - 2 * j)), ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hj : J.card ≤ n + 1 := (card_filter_le _ _).trans_eq (card_range _)
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul J T _ hbound).trans
    (Nat.mul_le_mul_right _ hj))

theorem tail05_card {Mn : Finset R3}
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n) (k : ℕ) :
    (Mn.filter (fun f => ∃ a F, Tail05 f a F ∧ 3 * k ≤ a.natDegree)).card ≤
      (n + 1) * 3 ^ (n - k) := by
  refine tail05_square_card n k _ ?_
  intro f hf
  obtain ⟨hf', a, F, h, hk⟩ := mem_filter.mp hf
  obtain ⟨hm, hd⟩ := (hMn f).mp hf'
  exact ⟨hm, hd, h.square hk⟩

theorem tail05_shift_card {Mn : Finset R3} {lam : ZMod 3} {h : R3}
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n)
    (hl : lam = 1 ∨ lam = -1) (hshift : ∀ f ∈ Mn, C lam * f + h ∈ Mn) (k : ℕ) :
    (Mn.filter (fun f => ∃ a F, Tail05 (C lam * f + h) a F ∧ 3 * k ≤ a.natDegree)).card ≤
      (n + 1) * 3 ^ (n - k) := by
  have hl' : lam ≠ 0 := by rcases hl with rfl | rfl <;> decide
  have hinj : Function.Injective (fun f : R3 => C lam * f + h) :=
    fun _ _ hxy => mul_left_cancel₀ (C_ne_zero.mpr hl') (add_right_cancel hxy)
  refine le_trans ?_ (tail05_card hMn k)
  refine card_le_card_of_injOn _ ?_ hinj.injOn
  intro f hf
  obtain ⟨hf', ht⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hshift f hf', ht⟩

theorem tail05_both_card {Mn : Finset R3} {lam : ZMod 3} {h : R3}
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n)
    (hl : lam = 1 ∨ lam = -1) (hshift : ∀ f ∈ Mn, C lam * f + h ∈ Mn) (k : ℕ) :
    (Mn.filter (fun f => (∃ a F, Tail05 f a F ∧ 3 * k ≤ a.natDegree) ∨
       (∃ a F, Tail05 (C lam * f + h) a F ∧ 3 * k ≤ a.natDegree))).card ≤
      2 * ((n + 1) * 3 ^ (n - k)) := by
  rw [filter_or, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (tail05_card hMn k)
    (tail05_shift_card hMn hl hshift k))

end Chowla05

/- TailSplit05 -/
/-! Partition the original signed sum by the full repeated prime powers of
both inputs. Only these two small factors are frozen in each progression. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e k : ℕ} {f a b F G : R3}

def tailBox (k : ℕ) : Finset R3 :=
  (basisBox (3 * k)).filter (fun a => a.Monic ∧ Powerful05 a)

theorem mem_tailBox : a ∈ tailBox k ↔ a.Monic ∧ Powerful05 a ∧ a.natDegree < 3 * k := by
  rw [tailBox, mem_filter, basisBox_mem]
  exact ⟨fun ⟨hl,hm,hp⟩ => ⟨hm,hp,(natDegree_lt_iff_degree_lt hm.ne_zero).mpr hl⟩,
    fun ⟨hm,hp,hl⟩ => ⟨(natDegree_lt_iff_degree_lt hm.ne_zero).mp hl,hm,hp⟩⟩

def tailLarge (k : ℕ) (f : R3) := ∃ a F, Tail05 f a F ∧ 3 * k ≤ a.natDegree

def tailGood (a F : R3) := Squarefree F ∧ IsCoprime a F

def tailHit (a f : R3) := f %ₘ a = 0 ∧ tailGood a (f /ₘ a)

theorem Tail05.hit (h : Tail05 f a F) : tailHit a f := by
  rw [tailHit, h.eq, mul_divByMonic_cancel_left _ h.ha]
  exact ⟨(modByMonic_eq_zero_iff_dvd h.ha).mpr (dvd_mul_right _ _),h.sq,h.cop⟩

theorem tailHit.decomp (h : tailHit a f) (ha : a.Monic) (hp : Powerful05 a)
    (hf : f.Monic) : Tail05 f a (f /ₘ a) := by
  obtain ⟨F,rfl⟩ := (modByMonic_eq_zero_iff_dvd ha).mp h.1
  have hg := h.2
  rw [mul_divByMonic_cancel_left _ ha] at hg ⊢
  exact ⟨ha, ha.of_mul_monic_left hf, rfl, hp, hg.1, hg.2⟩

theorem Tail05.large_iff (h : Tail05 f a F) : tailLarge k f ↔ 3*k ≤ a.natDegree := by
  constructor
  · rintro ⟨b,G,hb,hk⟩
    rwa [(h.unique hb).1]
  · exact fun hk => ⟨a,F,h,hk⟩

theorem tail_point (hf : f.Monic) (k : ℕ) (z : ℂ) :
    (∑ a ∈ tailBox k, if tailHit a f then z else 0) = if tailLarge k f then 0 else z := by
  obtain ⟨a,F,h⟩ := tail05_exists hf
  rw [h.large_iff]
  have hu (b : R3) (hb : b ∈ tailBox k) (ht : tailHit b f) : b = a := by
    obtain ⟨hm,hp,_⟩ := mem_tailBox.mp hb
    exact ((ht.decomp hm hp hf).unique h).1
  by_cases hk : 3*k ≤ a.natDegree
  · rw [ite_eq_left hk]
    refine sum_eq_zero fun b hb => ite_eq_right fun ht => ?_
    exact (mem_tailBox.mp hb).2.2.not_ge (by rwa [hu b hb ht])
  · rw [ite_eq_right hk, sum_eq_single_of_mem a (mem_tailBox.mpr ⟨h.ha,h.powerful,lt_of_not_ge hk⟩),
      ite_eq_left h.hit]
    exact fun b hb hne => ite_eq_right (fun ht => hne (hu b hb ht))

namespace Data

def tailShift (A : Data n d e) (f : R3) := C A.lam * f + A.h

def tailCore (A : Data n d e) (f : R3) : ℂ :=
  A.J f * (((A.Md.filter (fun D => f %ₘ D = 0)).sum (fun D => A.mu (f /ₘ D)) : ℤ) : ℂ) *
    (((A.Me.filter (fun M => A.tailShift f %ₘ M = 0)).sum
      (fun M => A.mu (A.tailShift f /ₘ M)) : ℤ) : ℂ)

def tailTerm (A : Data n d e) (f : R3) : ℂ := A.ψ (f - X^n) * A.tailCore f

def tailBad (A : Data n d e) (k : ℕ) : Finset R3 :=
  A.Mn.filter (fun f => tailLarge k f ∨ tailLarge k (A.tailShift f))

def tailError (A : Data n d e) (k : ℕ) : ℂ :=
  ((3 : ℂ)^n)⁻¹ * ∑ f ∈ A.tailBad k, A.tailTerm f

/-- In a fiber the arbitrary weight is evaluated at the original input
and the two complementary quotients. -/
def tailWeighted (A : Data n d e) (a b : R3) (W : R3 → R3 → R3 → ℂ) : ℂ :=
  ((3 : ℂ)^n)⁻¹ *
    ∑ f ∈ A.Mn.filter (fun f => f %ₘ a = 0 ∧ A.tailShift f %ₘ b = 0),
      A.ψ (f-X^n) * W f (f /ₘ a) (A.tailShift f /ₘ b)

def tailRow (A : Data n d e) (a b f F G : R3) : ℂ :=
  if tailGood a F ∧ tailGood b G then A.tailCore f else 0

def tailFiber (A : Data n d e) (a b : R3) := A.tailWeighted a b (A.tailRow a b)

theorem tailFiber_eq (A : Data n d e) (a b : R3) :
    A.tailFiber a b = ((3 : ℂ)^n)⁻¹ *
      ∑ f ∈ A.Mn, if tailHit a f then
        (if tailHit b (A.tailShift f) then A.tailTerm f else 0) else 0 := by
  rw [tailFiber, tailWeighted, sum_filter]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  by_cases h₁ : f %ₘ a = 0 <;> by_cases h₂ : A.tailShift f %ₘ b = 0 <;>
    by_cases h₃ : tailGood a (f /ₘ a) <;> by_cases h₄ : tailGood b (A.tailShift f /ₘ b) <;>
    simp [tailHit, tailRow, tailTerm, h₁, h₂, h₃, h₄]

theorem tailSplit (A : Data n d e) (k : ℕ) :
    A.val = (∑ a ∈ tailBox k, ∑ b ∈ tailBox k, A.tailFiber a b) + A.tailError k := by
  have hv : A.val = ((3:ℂ)^n)⁻¹ * ∑ f ∈ A.Mn, A.tailTerm f := by
    simp only [val, bilinear, tailTerm, tailCore, tailShift, mul_assoc]
    rfl
  rw [hv, tailError, tailBad, sum_filter]
  simp_rw [tailFiber_eq, ← mul_sum]
  rw [← mul_add]
  congr 1
  simp_rw [sum_comm (s := tailBox k) (t := A.Mn)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  have hm := ((A.hMn f).mp hf).1
  have hg : (A.tailShift f).Monic := ((A.hMn _).mp (A.hs _ hf)).1
  have inner (a : R3) :
      (∑ b ∈ tailBox k, if tailHit a f then
        (if tailHit b (A.tailShift f) then A.tailTerm f else 0) else 0) =
      if tailHit a f then (if tailLarge k (A.tailShift f) then 0 else A.tailTerm f) else 0 := by
    by_cases h : tailHit a f
    · simp only [ite_eq_left h]
      exact tail_point hg k _
    · simp only [ite_eq_right h, sum_const_zero]
  simp_rw [inner]
  rw [tail_point hm]
  by_cases h₁ : tailLarge k f <;> by_cases h₂ : tailLarge k (A.tailShift f) <;> simp [h₁,h₂]

theorem tailFiber_zero (A : Data n d e) (ha : a.Monic) (hb : b.Monic)
    (bad : ¬ (IsCoprime a b ∧ IsCoprime (a*b) A.h)) : A.tailFiber a b = 0 := by
  rw [tailFiber, tailWeighted, sum_eq_zero, mul_zero]
  intro f hf
  obtain ⟨_, hd, he⟩ := mem_filter.mp hf
  have hz := (A.hc f).2 fun h => bad (coprime_support A.hl h
    ((modByMonic_eq_zero_iff_dvd ha).mp hd) ((modByMonic_eq_zero_iff_dvd hb).mp he))
  simp only [tailRow, tailCore, hz, zero_mul, ite_self, mul_zero]

end Data
end
end Chowla05

/- TailInput05 -/
namespace Chowla05
open Chowla02 Polynomial Finset

/-- The only remaining analytic input for the triangle, stated before
any summation over the small repeated parts. The constants and threshold
are common to all degrees, polynomials, boxes and twists at each margin. -/
def MovingInput : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ (K c : ℝ) (n₀ : ℕ), 0 < K ∧ 0 < c ∧
    ∀ n d e : ℕ, n₀ ≤ n → Triangle η n d e →
    ∀ (A : Data n d e) (a b : R3), a.Monic → b.Monic → Powerful05 a → Powerful05 b →
      IsCoprime a b → IsCoprime (a*b) A.h →
      (a.natDegree:ℝ) + b.natDegree ≤ η*n/100 →
    ∀ (S : Finset R3), Box S (n-a.natDegree-b.natDegree) →
    ∀ u v : R3, u.degree < b.degree → b*v = C A.lam*a*u + A.h →
      (∀ x ∈ S, (b*x+u).Monic ∧ (b*x+u).natDegree = n-a.natDegree ∧
        (C A.lam*a*x+v).Monic ∧ (C A.lam*a*x+v).natDegree = n-b.natDegree) →
      A.MovingBound a b u v (n-a.natDegree-b.natDegree) S (K * (3:ℝ)^(-(c*(n:ℝ))))

theorem tail_choose_den {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ r : ℕ, 6 ≤ r ∧ ∀ n : ℕ, ∀ a ∈ tailBox (n/r), ∀ b ∈ tailBox (n/r),
      (a.natDegree:ℝ) + b.natDegree ≤ η*n/100 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (600 / η)
  have hrη := (div_lt_iff₀ hη).mp hr
  have hr' : 6 ≤ r := by
    have h : 6 ≤ (r:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast h
  refine ⟨r,hr',?_⟩
  intro n a ha b hb
  have ha' := (mem_tailBox.mp ha).2.2
  have hb' := (mem_tailBox.mp hb).2.2
  have hs : (a.natDegree:ℝ) + b.natDegree ≤ 6*((n/r:ℕ):ℝ) := by
    exact_mod_cast (show a.natDegree+b.natDegree ≤ 6*(n/r) by omega)
  have hq : ((n/r:ℕ):ℝ) * r ≤ n := by exact_mod_cast Nat.div_mul_le_self n r
  have h₁ := mul_le_mul_of_nonneg_left hq hη.le
  have h₂ := mul_le_mul_of_nonneg_left hrη.le (Nat.cast_nonneg (α := ℝ) (n/r))
  exact hs.trans (by linarith)

end Chowla05
