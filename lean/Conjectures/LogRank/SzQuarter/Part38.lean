import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.LogRank.SzQuarter.Part37

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentArity.Envelope
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
  {f : (A → I) → ℂ} {H R : ℝ} {y : I → ℂ}

def Pure (f : (A → I) → ℂ) (H : ℝ) : Prop :=
  ∀ x : Ball I, ‖poly f x.val‖ ≤ H

omit [DecidableEq I] in
lemma radial (u : I → ℂ) : ∃ x : Ball I, (cnorm u:ℂ) • x.val = u := by
  refine ⟨⟨unitDual (star u),dual_le _⟩,?_⟩
  simp only [unitDual,cnorm_star,star_star]
  rcases (cnorm_nn u).eq_or_lt with h|h
  · simp only [cnorm_eq_zero.mp h.symm,cnorm_zero,Complex.ofReal_zero,zero_smul]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') _

lemma part_scale (f : (A → I) → ℂ) (S : Finset A) (x y : I → ℂ) (c : ℂ) :
    poly (jet f S (c • x)) y = c^(Fintype.card A-S.card) * poly (jet f S x) y := by
  rw [jet_poly,jet_poly,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_compl]
  ring

lemma Good.all (h : Good f H R y) (hp : Pure f H) (S : Finset A) (x : Ball I) :
    ‖poly (jet f S x.val) y‖ ≤ H*R^S.card := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs,card_empty,pow_zero,mul_one,jet_empty]
    exact hp x
  exact h S hs x

theorem Good.envelope (h : Good f H R y) (hp : Pure f H) (z : I → ℂ) :
    ‖poly f z‖ ≤ H*(R+cnorm (z-y))^Fintype.card A := by
  obtain ⟨x,hx⟩ := radial (z-y)
  have he : z = (cnorm (z-y):ℂ) • x.val + y := by rw [hx,sub_add_cancel]
  conv_lhs => rw [he,poly_add]
  refine (norm_sum_le _ _).trans ?_
  have hb := sum_pow_mul_eq_add_pow R (cnorm (z-y)) (univ : Finset A)
  rw [powerset_univ,card_univ] at hb
  rw [← hb,mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [part_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cnorm_nn _)]
  refine (mul_le_mul_of_nonneg_left (h.all hp S x) (pow_nonneg (cnorm_nn _) _)).trans
    (le_of_eq ?_)
  ring

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Gaussian
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {M L d n : ℕ} {s : Site Ω}
  {H B ε : ℝ} {f : (A → I) → ℂ}

theorem Smooth.symmetric (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) (hp : Pure f H)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hev : 2*(Fintype.card A:ℝ)*ε = 1)
    (hM : 16*Fintype.card I / ε^2 ≤ (M:ℝ))
    (hMd : 2*(n*Fintype.card A)^2 ≤ M) (hd : n*Fintype.card A ≤ d)
    (hn : Fintype.card A ≤ n)
    (hr : 4*(radius A B L + 4)^2 ≤ ε^2*(↑(n*Fintype.card A:ℕ):ℝ)) :
    cnorm (sym (repeated f n)) ≤ (1024 * H)^n := by
  let p := draws s I M
  have hc := gaussian_concentrated s he (by linarith only [hu]) h.mesh hM
  obtain ⟨t,ht,hs,ht'⟩ := hc _ (h.good hh hf)
  refine remove_factorial h.slots hn hh.le hev ((lower f h.circ hd h.mesh hMd).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (by positivity))
  rw [← E_mul_left]
  refine p.E_mono fun z _ => ?_
  obtain ⟨y,hy,hy'⟩ := hs z
  refine absorb_power h.slots (h.slots.trans_le hn) he hu hev (ht z) hr hh.le
    h.radius_pos.le (norm_nonneg _) ((hy.envelope hp _).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg h.radius_pos.le (cnorm_nn _))
      (add_le_add le_rfl hy') _) hh.le

def length (A : Type) [Fintype A] (B : ℝ) : ℕ := ⌈16*Fintype.card A*B^2⌉₊

omit [DecidableEq A] in
lemma length_bound (hm : 0 < Fintype.card A) (hb : 1 ≤ B) :
    (length A B:ℝ) ≤ 17*Fintype.card A*B^2 := by
  have hm' : 1 ≤ (Fintype.card A:ℝ) := by exact_mod_cast hm
  have hv := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ (n := 2) hb)
  unfold length
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  linarith only [hv]

omit [DecidableEq A] in
lemma radius_bound (hm : 0 < Fintype.card A) (hb : 1 ≤ B) :
    radius A B (length A B) + 4 ≤ 1100 * (Fintype.card A:ℝ)^4 * B^3 := by
  have hm' : 1 ≤ (Fintype.card A:ℝ) := by exact_mod_cast hm
  have hv := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) hm') (one_le_pow₀ (n := 3) hb)
  unfold radius scale trials
  rw [Nat.cast_mul]
  have hw := mul_le_mul_of_nonneg_left (length_bound hm hb)
    (by positivity : 0 ≤ 64*(Fintype.card A:ℝ)^3 * B)
  linarith only [hw,hv]

lemma radius_condition {m : ℝ} {R : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ B) (hr : 0 ≤ R)
    (hr' : R + 4 ≤ 1100 * m^4 * B^3)
    (hn : (5000*m*B)^10 ≤ (n:ℝ)) :
    4*(R+4)^2 ≤ (1/(2*m))^2*(n*m) := by
  have hp : 0 < m := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  field_simp
  refine le_trans ?_ hn
  calc
    _ = 19360000*m^9*B^6 := by ring
    _ ≤ (5000:ℝ)^10*m^10*B^10 := by gcongr <;> norm_num
    _ = _ := by ring

theorem symmetric_bound (hm : 0 < Fintype.card A) (hb : 1 ≤ B) (hh : 0 < H)
    (hf : JetBound f H B) (hp : Pure f H)
    (hn : (5000*(Fintype.card A:ℝ)*B)^10 ≤ (n:ℝ)) :
    cnorm (sym (repeated f n)) ≤ (1024 * H)^n := by
  let m := Fintype.card A
  let L := length A B
  let ε := 1/(2*(m:ℝ))
  let d := n*m + 2*trials A L*m
  let M := 1 + 2*(n*m)^2 + ⌈16*Fintype.card I / ε^2⌉₊
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm'' : 0 < (m:ℝ) := by linarith only [hm']
  have hl : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hs : Smooth A (circle d) M L d B :=
    ⟨circle_orthogonal d,by unfold M; omega,hl,Nat.le_ceil _,Nat.le_add_left _ _,hm,hb⟩
  have he : 2*(m:ℝ)*ε = 1 := by unfold ε; field_simp
  have hu : ε ≤ 1/2 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith only [hm']))
  have hM : 16*Fintype.card I / ε^2 ≤ (M:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have ht : m ≤ n := by
    have hmB : (m:ℝ) ≤ 5000*(m:ℝ)*B := by
      exact (show (m:ℝ) ≤ 5000*m by linarith).trans (le_mul_of_one_le_right (by positivity) hb)
    exact Nat.cast_le.mp (hmB.trans ((le_self_pow₀ (hm'.trans hmB) (by decide : 10 ≠ 0)).trans hn))
  refine hs.symmetric hh hf hp (by unfold ε; positivity) hu he hM
    (by change 2*(n*m)^2 ≤ M; unfold M; omega) (Nat.le_add_right _ _) ht ?_
  rw [Nat.cast_mul]
  exact radius_condition hm' hb hs.radius_pos.le (radius_bound hm hb) hn

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Grouping
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

def Grouping : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ},
    Budget I m n p A m₀ S k q C D Z L Lr →
    NoProduct u q p (m+1) m₀ A → u.ensemble.Isotropic 2 → Scalar μ k 1 u.v →
    ∀ F : Matrix (Option (Fin m) → I) I ℝ, Ready F S p →
      Usual μ q 10000 (fun x =>
        let w := lift (F *ᵥ u.v x)
        let H := 10^4*√S*Z^2
        Transport.Pure w H ∧ Transport.JetBound w H (S^1000))

end LogRank.TangentArity.Cut
end

-- LogRank.TangentTaylor.Scalar
noncomputable section
namespace LogRank.TangentArity.Cut.Taylor
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law Prune Transport
open scoped Classical Matrix Kronecker ComplexOrder

variable {S Z a b : ℝ}

def bonus (t n : ℕ) : ℝ :=
  if t = 0 then 11 * √((n:ℝ)+1) else if t = 1 then 11 else 0

def bound (S Z : ℝ) (r t n : ℕ) :=
  principal S Z t r * (1 / S^2 + 1)^n + bonus t n

lemma bonus_nn (t n : ℕ) : 0 ≤ bonus t n := by
  unfold bonus
  split_ifs <;> positivity

lemma bonus_zero (t : ℕ) : bonus t 0 = extra t := by
  unfold bonus extra
  split_ifs <;> simp <;> omega

lemma bonus_succ (hab : a^2+b^2 ≤ 1) (t n : ℕ) :
    a * bonus t n + b * bonus (t+1) n ≤ bonus t (n+1) := by
  have ha : a ≤ 1 := by nlinarith only [hab, sq_nonneg b]
  by_cases h : t = 0
  · subst t
    simp only [bonus, ↓reduceIte, zero_add, one_ne_zero, Nat.cast_add, Nat.cast_one]
    let u := √((n:ℝ)+1)
    have hu : u^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hsq : (a*u+b)^2 ≤ (n:ℝ)+1+1 := by
      calc
        (a*u+b)^2 ≤ (a^2+b^2)*(u^2+1) := by nlinarith only [sq_nonneg (a-b*u)]
        _ ≤ 1*(u^2+1) := mul_le_mul_of_nonneg_right hab (by positivity)
        _ = _ := by rw [hu, one_mul]
    have hh := Real.le_sqrt_of_sq_le hsq
    unfold u at hh
    linarith only [hh]
  · have he : t + 1 ≠ 1 := by omega
    simp only [bonus, h, he, Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
    split <;> linarith only [ha]

lemma bound_zero (S Z : ℝ) (r t : ℕ) :
    bound S Z r t 0 = principal S Z t r + extra t := by
  simp [bound, bonus_zero]

lemma bound_cut (hS : 1 ≤ S) (hZ : 1 ≤ Z) (r t n : ℕ) :
    Z / S^(2*t) ≤ bound S Z r t n := by
  have hs : 0 < S := by linarith
  have hz : 0 < Z := by linarith
  unfold bound principal
  refine le_add_of_le_of_nonneg ?_ (bonus_nn _ _)
  refine le_mul_of_one_le_right ?_ (one_le_pow₀ (le_add_of_nonneg_left (by positivity))) |>.trans' ?_
  · positivity
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hz.le
      (one_le_pow₀ (one_le_pow₀ hS))) (by positivity)

lemma bound_succ (hS : 1 ≤ S) (hZ : 1 ≤ Z) (hab : a^2+b^2 ≤ 1) (r t n : ℕ) :
    a * bound S Z r t n + b * bound S Z r (t+1) n ≤ bound S Z r t (n+1) := by
  have hs : 0 < S := by linarith
  have hz : 0 < Z := by linarith
  have ha : a ≤ 1 := by nlinarith only [hab, sq_nonneg b]
  have hb : b ≤ 1 := by nlinarith only [hab, sq_nonneg a]
  let u := (1 / S^2 + 1)^n
  have hp (t) : 0 ≤ principal S Z t r * u := by unfold principal u; positivity
  have he : principal S Z t r * (1 / S^2 + 1)^(n+1) =
      principal S Z t r * u + principal S Z (t+1) r * u := by
    unfold principal u
    rw [pow_succ, Nat.mul_add, Nat.mul_one, pow_add S]
    ring
  unfold bound
  rw [he, mul_add a, mul_add b, add_add_add_comm]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (hp _) ha)
    (mul_le_of_le_one_left (hp _) hb)) (bonus_succ hab t n)

lemma bound_final (hS : 1000 ≤ S) (hZ : 1 ≤ Z) (r n : ℕ) (hn : (n:ℝ) ≤ S) :
    bound S Z r 0 n ≤ 10^4*√S*Z^2*(S^1000)^r := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := by linarith
  have hz : 0 < Z := by linarith
  have hu : 1 ≤ (S^1000)^r := one_le_pow₀ (one_le_pow₀ hs)
  have hv : 1 ≤ √S := Real.one_le_sqrt.mpr hs
  have hdeg : (1 / S^2 + 1)^n ≤ 2 := by
    apply degree_sum (by positivity)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith only [hn,hS]
  have hsmall : √((n:ℝ)+1) ≤ 2 * √S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hs'.le]
    linarith
  have h₁ : Z * (S^1000)^r ≤ √S * Z^2 * (S^1000)^r :=
    mul_le_mul_of_nonneg_right ((show Z ≤ Z^2 by nlinarith only [hZ]).trans
      (le_mul_of_one_le_left (sq_nonneg Z) hv)) (by positivity)
  have h₂ : √S ≤ √S * Z^2 * (S^1000)^r :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg S) (one_le_pow₀ hZ)).trans
      (le_mul_of_one_le_right (by positivity) hu)
  simp only [bound, principal, Nat.mul_zero, pow_zero, div_one, bonus, ↓reduceIte]
  linarith only [h₁, h₂, hsmall, mul_le_mul_of_nonneg_left hdeg
    (show 0 ≤ Z * (S^1000)^r by positivity), Real.sqrt_nonneg S]

end LogRank.TangentArity.Cut.Taylor
end

-- LogRank.TangentTaylor.Split
noncomputable section
namespace LogRank.TangentArity.Cut.Taylor
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law Prune Transport
open scoped Classical Matrix Kronecker ComplexOrder

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {R T U : Finset A} {i : A} {w : Words I R → ℂ} {x y z : I → ℂ} {a b : ℝ}

def blend (U : Finset A) (x y : I → ℂ) (i : A) := if i ∈ U then x else y

def term (f : (A → I) → ℂ) (R T U : Finset A) (w : Words I R → ℂ)
    (x y z : I → ℂ) :=
  ∑ v, f v * ((∏ j ∈ T, z (v j)) * w (trim R v) *
      ∏ j ∈ (T ∪ R)ᶜ, blend U x y j (v j))

omit [DecidableEq I] in
lemma term_empty (f : (A → I) → ℂ) (R T : Finset A) (w : Words I R → ℂ) (x y z : I → ℂ) :
    term f R T ∅ w x y z = form f T R z w (word y) := by
  unfold term form dotProduct
  refine sum_congr rfl fun v _ => ?_
  have h : word y (trim (T ∪ R)ᶜ v) = ∏ j ∈ (T ∪ R)ᶜ, y (v j) :=
    prod_coe_sort _ (fun j => y (v j))
  simp [blend, h]

lemma term_start (f : (A → I) → ℂ) (R : Finset A) (w : Words I R → ℂ) (x y z : I → ℂ) :
    term f R ∅ Rᶜ w x y z = jet f R x ⬝ᵥ w := by
  rw [Transport.jet, part_test, term, empty_union]
  refine sum_congr rfl fun v _ => ?_
  have he : (∏ j ∈ Rᶜ, blend Rᶜ x y j (v j)) = ∏ j ∈ Rᶜ, x (v j) :=
    prod_congr rfl fun j hj => by rw [blend, ite_eq_left hj]
  rw [he, prod_empty]
  ring

omit [DecidableEq I] in
lemma term_step (f : (A → I) → ℂ) (w : Words I R → ℂ) (z : I → ℂ)
    (hx : x = (a:ℂ) • y + (b:ℂ) • z) (hi : i ∈ (T ∪ R)ᶜ) (hu : i ∉ U) :
    term f R T (insert i U) w x y z =
      (a:ℂ) * term f R T U w x y z + (b:ℂ) * term f R (insert i T) U w x y z := by
  have hit : i ∉ T := fun ht => mem_compl.mp hi (mem_union_left _ ht)
  have hc : (insert i T ∪ R)ᶜ = (T ∪ R)ᶜ.erase i := by
    ext j
    simp only [mem_erase, mem_compl, mem_union, mem_insert]
    tauto
  unfold term
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h :
      (∏ j ∈ (T ∪ R)ᶜ.erase i, blend (insert i U) x y j (v j)) =
        ∏ j ∈ (T ∪ R)ᶜ.erase i, blend U x y j (v j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [blend, (mem_erase.mp hj).1]
  have hx' : x (v i) = (a:ℂ) * y (v i) + (b:ℂ) * z (v i) := congrFun hx (v i)
  rw [prod_insert hit, hc, ← mul_prod_erase _ (fun j => blend (insert i U) x y j (v j)) hi,
    ← mul_prod_erase _ (fun j => blend U x y j (v j)) hi, h,
    show blend (insert i U) x y i = x by simp [blend],
    show blend U x y i = y by simp [blend, hu], hx']
  ring

def unpack (I : Type) (h : Disjoint T R) (v : Words I Tᶜ) :
    Words I R × Words I (T ∪ R)ᶜ :=
  (fun i => v ⟨i.val,mem_compl.mpr fun ht => disjoint_left.mp h ht i.property⟩,
   fun i => v ⟨i.val,mem_compl.mpr fun ht => mem_compl.mp i.property (mem_union_left _ ht)⟩)

omit [Fintype I] [DecidableEq I] in
lemma unpack_injective (h : Disjoint T R) : Function.Injective (unpack I h) := by
  intro u v huv
  funext i
  by_cases hi : i.val ∈ R
  · exact congrFun (congrArg Prod.fst huv) ⟨i.val,hi⟩
  · exact congrFun (congrArg Prod.snd huv) ⟨i.val,mem_compl.mpr fun e =>
      (mem_union.mp e).elim (mem_compl.mp i.property) hi⟩

lemma term_cut {f : (A → I) → ℂ} {S Z : ℝ} {p : ℕ} (h : Disjoint T R)
    (hT : T.card = p) (hr : Remainder f p S Z z)
    (hw : cnorm w ≤ 1) (hx : cnorm x ≤ 1) (hy : cnorm y ≤ 1) (U : Finset A) :
    ‖term f R T U w x y z‖ ≤ Z / S^(2*T.card) := by
  let g : Words I (T ∪ R)ᶜ → ℂ :=
    product (I:=↥((T ∪ R)ᶜ)) (W:=fun _ => I) (fun i => blend U x y i.val)
  have hg : cnorm g ≤ 1 := by
    refine cprod_one (V:=fun _ : ↥((T ∪ R)ᶜ) => I) (v:=fun i => blend U x y i.val) fun i => ?_
    unfold blend
    split <;> assumption
  let w' := pair w g ∘ unpack I h
  have hw' : cnorm w' ≤ 1 := by
    have h₀ : cnorm (pair w g) ≤ 1 := by
      rw [cnorm_pair]
      exact (mul_le_of_le_one_right (cnorm_nn _) hg).trans hw
    refine le_trans ?_ h₀
    apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_sq,cnorm_sq]
    have hh := sum_le_univ_sum_of_nonneg (s:=univ.image (unpack I h))
      (f:=fun v => ‖pair w g v‖^2) (fun _ => sq_nonneg _)
    rwa [sum_image (unpack_injective h).injOn] at hh
  have he : term f R T U w x y z = form f T Tᶜ z w' (fun _ => 1) := by
    unfold term form dotProduct
    refine sum_congr rfl fun v _ => ?_
    have hv : w' (trim Tᶜ v) = w (trim R v) * ∏ j ∈ (T ∪ R)ᶜ, blend U x y j (v j) :=
      congrArg (w (trim R v) * ·) (prod_coe_sort (T ∪ R)ᶜ (fun j => blend U x y j (v j)))
    simp only [hv, mul_one, mul_assoc]
  rw [he]
  exact hr T hT w' hw'

end LogRank.TangentArity.Cut.Taylor
end

-- LogRank.TangentTaylor.Main
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law Prune Transport
open scoped Classical Matrix Kronecker ComplexOrder

namespace Taylor

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {R T : Finset A} {w : Words I R → ℂ} {x y z : I → ℂ} {f : (A → I) → ℂ}
  {S Z a b : ℝ} {p : ℕ}

theorem term_bound (hS : 1 ≤ S) (hZ : 1 ≤ Z)
    (hx : cnorm x ≤ 1) (hy : cnorm y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 ≤ 1)
    (he : x = (a:ℂ) • y + (b:ℂ) • z)
    (h₀ : Initial f p S Z y z) (hp : Remainder f p S Z z)
    (hR : R.card < p) (hw : cnorm w ≤ 1) (hT : T.card ≤ p)
    (hd : Disjoint T R) (U : Finset A) (hu : U ⊆ (T ∪ R)ᶜ) :
    ‖term f R T U w x y z‖ ≤ bound S Z R.card T.card U.card := by
  induction U using Finset.induction_on generalizing T with
  | empty =>
    rcases hT.eq_or_lt with ht | ht
    · exact (term_cut hd ht hp hw hx hy _).trans (bound_cut hS hZ _ _ _)
    · rw [term_empty, card_empty, bound_zero]
      exact h₀ T R hd ht hR w hw
  | @insert i U hi ih =>
    rcases hT.eq_or_lt with ht | ht
    · exact (term_cut hd ht hp hw hx hy _).trans (bound_cut hS hZ _ _ _)
    have hi' := hu (mem_insert_self i U)
    have h₁ : i ∉ T := fun h => mem_compl.mp hi' (mem_union_left _ h)
    have h₂ : i ∉ R := fun h => mem_compl.mp hi' (mem_union_right _ h)
    have hsub : U ⊆ (T ∪ R)ᶜ := (subset_insert i U).trans hu
    have hsub' : U ⊆ (insert i T ∪ R)ᶜ := by
      intro j hj
      refine mem_compl.mpr fun h => ?_
      rcases mem_union.mp h with ht'|hr
      · rcases mem_insert.mp ht' with rfl|h
        · exact hi hj
        · exact mem_compl.mp (hsub hj) (mem_union_left _ h)
      · exact mem_compl.mp (hsub hj) (mem_union_right _ hr)
    have hc : (insert i T).card ≤ p := by rw [card_insert_of_notMem h₁]; omega
    have hd' : Disjoint (insert i T) R := disjoint_insert_left.mpr ⟨h₂,hd⟩
    have h := ih hc hd' hsub'
    rw [card_insert_of_notMem h₁] at h
    rw [term_step f w z he hi' hi, card_insert_of_notMem hi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih hT hd hsub) ha)
      (mul_le_mul_of_nonneg_left h hb)).trans (bound_succ hS hZ hab _ _ _)

end Taylor

theorem taylor_expansion : Expand := by
  intro A I _ _ _ _ p S Z a b f x y z _ hS hZ hA hx hy _ ha hb hab he h₀ hp R hR w hw
  rw [← Taylor.term_start f R w x y z]
  have hn : (Rᶜ.card:ℝ) ≤ S := (Nat.cast_le.mpr (card_le_univ _)).trans hA
  refine le_trans ?_ (Taylor.bound_final hS hZ R.card _ hn)
  exact Taylor.term_bound (by linarith only [hS]) hZ hx hy ha hb hab he h₀ hp hR hw
    (by simp) (by simp) _ (by simp)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Grouped
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer CubePower
open ScaleModel hiding word jet
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

open Transport

lemma empty_pair (f : (A → I) → ℂ) (x : I → ℂ) :
    jet f ∅ x ⬝ᵥ word x = poly f x :=
  jet_empty f x x

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

set_option maxHeartbeats 600000 in
theorem outcome :
    Usual μ q 10000 (fun x =>
      let w := lift (F *ᵥ u.v x)
      let H := 10^4*√S*Z^2
      Pure w H ∧ JetBound w H (S^1000)) := by
  let e := splitNet u h.g.room h.g.inverse (h.count.trans h.g.size)
    (h.ready.1.mono h.g.cap)
  have h₀ := Usual.every (F:=fun i => GridGood u F p S Z (e.w i))
    h.g.room (by decide : 100 ≤ 19994) e.size (fun i => h.at_point (e.unit i))
  have h₁ := h₀.and (h.remainder.weaken h.g.room (by decide)) h.g.room
  refine (h₁.weaken h.g.room (by decide : 10000 ≤ 19993)).mono fun x hx he => ?_
  let f := lift (F *ᵥ u.v x)
  let H := 10^4*√S*Z^2
  have hp (v : Ball I) (R : Finset A) (w : Words I R → ℂ) (hw : cnorm w ≤ 1) :
      ‖jet f R v.val ⬝ᵥ w‖ ≤ H*(S^1000)^R.card := by
    rcases lt_or_ge R.card p with hr|hr
    · obtain ⟨a,b,y,z,ha,hb,hs,hy,hz,hv,j,hj⟩ := e.split v.val v.property
      have hi := h.interpolate hx hy (e.unit j) hj hz (he.1 j)
      have ht := he.2 z hz
      exact taylor_expansion h.g.order h.g.base h.g.z h.count v.property hy hz.1 ha hb hs hv
        hi ht R hr w hw
    exact h.large_jet hx R hr _ v.property w hw
  refine ⟨fun v => ?_,fun R _ v => cnorm_dual_bound (hp v R)⟩
  have ht := hp v ∅ (word v.val) (word_unit v.property)
  rw [empty_pair,card_empty,pow_zero,mul_one] at ht
  exact ht

end Trial

theorem grouping : Grouping := by
  intro X I _ _ _ μ u m n p E m₀ L Lr S k q C D Z g hn hi hs F hf
  have hh : Trial u F m n p E m₀ S k q C D Z L Lr := by
    refine ⟨g,?_,?_,hi,hs,hf⟩
    · rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      exact g.count
    rw [Fintype.card_option,Fintype.card_fin]
    exact hn
  exact hh.outcome

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Choice
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts

def toll (S Z : ℝ) := log (10^10 * √S * Z^3)

structure Size (I : Type) [Fintype I] (r k S : ℝ) : Prop where
  dimension : 1 ≤ r
  large : 2 ≤ k
  scale : 2 ≤ S
  logdim : log (Fintype.card I : ℝ) ≤ S
  bound : (Fintype.card I : ℝ) ≤ k^r
  control : 2 * TangentStates.exponent r * log S ≤ log k

def Choice (C : ℝ) (L Lr B A H : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] {K D e : ℝ} {n : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1/10 →
    (2+D/e+log (2+log K))^H ≤ log (n:ℝ) → (2+D/e+log (n:ℝ))^H ≤ log K →
    K^(e/2000) ≤ (Fintype.card I:ℝ) → (Fintype.card I:ℝ) ≤ K^D →
    let r := D/e
    let k := K^e
    let q := K^(e/10^5)
    1 < n ∧ 1000 ≤ log (n:ℝ) ∧ ∃ (N J : ℕ),
      32*(20*TangentStates.exponent r) ≤ slope N ∧
      Size I r k (((100*n)^(jump J ^ N) : ℕ) : ℝ) ∧
      ∀ t : ℕ, t < N → ∀ j : ℕ, J ≤ j → j < jump J →
        let i := jump J ^ t
        let S := (((100*n)^i : ℕ) : ℝ)
        let u := (100*n)^(j*i)
        ∀ m : ℕ, 0 < m → m < (100*n)^i →
          Size I r k S ∧ m+1 ≤ ⌈(n:ℝ)^((2+r)^B)⌉₊ ∧
          ∃ (p : ℕ) (Z : ℝ), (p:ℝ) ≤ (2+r)^B ∧
            Budget I m u p A n S k q C r Z L Lr ∧
            2*toll S Z + 2*(log (2*(meanLimit r S+1))+7) ≤ charge (100*n) i t

def Choices : Prop :=
  ∀ (C : ℝ) (L Lr : ℕ), 1 ≤ C →
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Choice C L Lr B A H

end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.CutSpec
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def CutStatement : Prop :=
  ∀ {I : Type} [Fintype I] {m j p L Lr : ℕ} {S k C r F : ℝ},
    1 ≤ m → (m:ℝ)+1 ≤ S → 2 ≤ p → 1 ≤ j → j ≤ 2*p →
    1 ≤ C → C ≤ F → 1 ≤ r → r ≤ F → (p:ℝ) ≤ F →
    10^20 ≤ F → F^100 ≤ log S → 1000 ≤ S →
    2 ≤ k → (log S)^(100*(L+Lr+1)) ≤ log k →
    1 ≤ (Fintype.card I:ℝ) → log (Fintype.card I:ℝ) ≤ S →
    (Fintype.card I:ℝ) ≤ k^r →
    CutBudget I m j S k (k^(1/100000:ℝ)) C (S^p) (1/S^(1000*p)) L Lr
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Levels
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def stride : ℕ := 20000

lemma stride_le : (jump stride:ℝ) ≤ (3/2:ℝ)^50 := by
  norm_num [jump,stride]

lemma index_slope (t : ℕ) : ((jump stride ^ t:ℕ):ℝ) ≤ slope t ^ 50 := by
  rw [Nat.cast_pow,slope,← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) stride_le t

lemma choose_level {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 32*(20*exponent r) ≤ slope N ∧ slope N ≤ 1000 * exponent r := by
  have hg := exponent_ge hr
  have h : ∃ n : ℕ, 32*(20*exponent r) ≤ slope n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (32*(20*exponent r)) (by norm_num : (1:ℝ) < 3/2)
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases he : Nat.find h with
  | zero => rw [slope,pow_zero]; linarith only [hg]
  | succ m =>
    have hm := lt_of_not_ge (Nat.find_min h (show m < Nat.find h by omega))
    rw [show slope (m+1) = slope m * (3/2) by rw [slope,slope,pow_succ]]
    linarith only [hm,hg]

lemma exponent_budget {r : ℝ} (hr : 1 ≤ r) : 1000 * exponent r ≤ (2+r)^100 := by
  have h₁ : 1000 * (10^6:ℝ)^6 ≤ (2+r)^94 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by linarith only [hr]) 94)
    norm_num
  rw [exponent,mul_pow,← mul_assoc,show 100 = 94+6 from rfl,pow_add]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by linarith only [hr])
    (by linarith only [hr]) 6) (by positivity) (by positivity)

structure Levels (r F : ℝ) (p N : ℕ) : Prop where
  dimension : 1 ≤ r
  ratio : r ≤ F
  large : 10^20 ≤ F
  order : 2 ≤ p
  cost : 10 * exponent r ≤ p
  bounded : (p:ℝ) ≤ F
  final : 32*(20*exponent r) ≤ slope N
  index : ((jump stride ^ N : ℕ):ℝ) ≤ F

def degree (C : ℝ) := 5000 + ⌈C⌉₊

theorem levels {r : ℝ} (hr : 1 ≤ r) (C : ℝ) :
    let F := (2+r)^(degree C)
    C ≤ F ∧ ∃ p N, Levels r F p N := by
  intro F
  have hg := exponent_ge hr
  have h₂ : (2:ℝ) ≤ 2+r := by linarith only [hr]
  have h₁ : (1:ℝ) ≤ 2+r := by linarith only [hr]
  have hF (i : ℕ) (hi : i ≤ degree C) : (2+r)^i ≤ F := pow_le_pow_right₀ h₁ hi
  have he : 1000 * exponent r ≤ F := (exponent_budget hr).trans (hF 100 (by unfold degree; omega))
  have hc : (⌈C⌉₊:ℝ) ≤ (2:ℝ)^⌈C⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨(Nat.le_ceil C).trans ((hc.trans (pow_le_pow_left₀ (by norm_num) h₂ _)).trans
    (hF _ (by unfold degree; omega))),?_⟩
  obtain ⟨N,hn,hu⟩ := choose_level hr
  have hp := Nat.le_ceil (10*exponent r)
  have hp' := Nat.ceil_lt_add_one (by linarith only [hg] : 0 ≤ 10 * exponent r)
  refine ⟨⌈10*exponent r⌉₊,N,hr,?_,?_,?_,hp,by linarith only [he,hg,hp'],hn,?_⟩
  · apply le_trans _ (hF 1 (by unfold degree; omega))
    rw [pow_one]
    linarith
  · apply le_trans _ (hF 100 (by unfold degree; omega))
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ 100)
    norm_num
  · have : (2:ℝ) ≤ (⌈10*exponent r⌉₊:ℝ) := by linarith only [hp,hg]
    exact_mod_cast this
  · refine (index_slope N).trans ?_
    refine (pow_le_pow_left₀ (zero_le_one.trans (slope_one N))
      (hu.trans (exponent_budget hr)) 50).trans ?_
    rw [← pow_mul]
    exact hF _ (by unfold degree; omega)
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Logs
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

variable {x y : ℝ}

lemma tower_aux (hy : 10^20 ≤ y) : 4 * log y ≤ y/10000 := by
  have hp : 0 ≤ y := by linarith only [hy]
  have h : √y ≤ y / 80000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hy hp]
  linarith only [log_sqrt hp,log_le_self (Real.sqrt_nonneg y),h]

lemma tower (hx : 0 < x) (hy : 10^20 ≤ log x) : (log x)^4 ≤ x := by
  have hp : 0 < log x := by linarith only [hy]
  rw [← log_le_log_iff (by positivity) hx,log_pow]
  norm_num
  linarith only [tower_aux hy,hy]

lemma large_nat {n : ℕ} (hn : 1000 ≤ log (n:ℝ)) : 1000 ≤ n := by
  have h := hn.trans (log_le_self (Nat.cast_nonneg _))
  exact_mod_cast h

lemma log_mul_base {n : ℕ} (hn : 1000 ≤ log (n:ℝ)) :
    log (n:ℝ) ≤ log ((100*n:ℕ):ℝ) ∧ log ((100*n:ℕ):ℝ) ≤ 2*log (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := large_nat hn; omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hn'.ne']
  constructor
  · exact le_add_of_nonneg_left (log_nonneg (by norm_num))
  · linarith only [hn,log_le_self (by norm_num : (0:ℝ) ≤ 100)]

lemma log_power {n i : ℕ} (hn : 1000 ≤ log (n:ℝ)) (hi : 1 ≤ i) :
    log (n:ℝ) ≤ log (((100*n)^i:ℕ):ℝ) ∧ log (((100*n)^i:ℕ):ℝ) ≤ 2*i*log (n:ℝ) := by
  rw [Nat.cast_pow,log_pow]
  have hh := log_mul_base hn
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  refine ⟨hh.1.trans (le_mul_of_one_le_left (by linarith only [hh.1,hn]) hi'),?_⟩
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh.2 (by positivity)

lemma count_index {F r : ℝ} {n i a m : ℕ} (hn : 1000 ≤ log (n:ℝ))
    (hr : 1 ≤ r) (hF : F = (2+r)^a) (hi : (i:ℝ) ≤ F)
    (hm : m < (100*n)^i) : m+1 ≤ ⌈(n:ℝ)^((2+r)^(a+1))⌉₊ := by
  have hn' : (100:ℝ) ≤ (n:ℝ) := by linarith only [hn,log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  have h : (((100*n)^i:ℕ):ℝ) ≤ (n:ℝ)^((2+r)^(a+1)) := by
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ ((n:ℝ)^2)^i :=
        pow_le_pow_left₀ (by positivity) (by rw [sq]; gcongr) _
      _ = (n:ℝ)^((2:ℝ)*i) := by rw [rpow_mul_natCast (by positivity),rpow_two]
      _ ≤ _ := by
        apply rpow_le_rpow_of_exponent_le (by linarith only [hn'])
        rw [pow_succ',← hF]
        exact mul_le_mul (by linarith only [hr]) hi (by positivity) (by positivity)
  apply (show m+1 ≤ _ from hm).trans
  exact_mod_cast h.trans (Nat.le_ceil _)
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Span
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def depth (L Lr : ℕ) := 100*(L+Lr+1)

structure Span (S k F : ℝ) (L Lr : ℕ) : Prop where
  scale : 1000 ≤ S
  large : 10^20 ≤ F
  first : F^100 ≤ log S
  base : 2 ≤ k
  second : (log S)^(depth L Lr) ≤ log k

namespace Span

variable {S k F : ℝ} {L Lr : ℕ} (h : Span S k F L Lr)
include h

lemma f_one : 1 ≤ F := by linarith only [h.large]

lemma positive : 0 < S := by linarith only [h.scale]

lemma k_pos : 0 < k := by linarith only [h.base]

lemma first_le : F ≤ log S :=
  (le_self_pow₀ h.f_one (by decide : 100 ≠ (0:ℕ))).trans h.first

lemma logs : 10^20 ≤ log S := h.large.trans h.first_le

lemma y_one : 1 ≤ log S := h.f_one.trans h.first_le

lemma y_pos : 0 < log S := zero_lt_one.trans_le h.y_one

lemma second_le : (log S)^3 ≤ log k :=
  (pow_le_pow_right₀ h.y_one (by unfold depth; omega : 3 ≤ depth L Lr)).trans h.second

lemma cube : (log S)^2 * log S ≤ log k := by rw [← pow_succ]; exact h.second_le

lemma fits {t : ℕ} (ht : (t:ℝ) ≤ 10^10 * F) : S^t ≤ k^(1/100000:ℝ) := by
  have hs := h.positive
  have hk := h.k_pos
  have ht' : (t:ℝ) ≤ (log S)^2 / 100000 := by
    have hh : (10:ℝ)^10 * F ≤ 10^10 * log S :=
      mul_le_mul_of_nonneg_left h.first_le (by norm_num)
    nlinarith only [ht,hh,mul_le_mul_of_nonneg_right h.logs h.y_pos.le]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hk]
  linarith only [h.cube,mul_le_mul_of_nonneg_right ht' h.y_pos.le]

lemma room : Room k (k^(1/100000:ℝ)) := by
  refine ⟨?_,?_⟩
  · have ht := h.fits (t := 1) (by push_cast; linarith only [h.f_one])
    rw [pow_one] at ht
    linarith only [h.scale,ht]
  · rw [← rpow_mul_natCast h.k_pos.le]
    norm_num

lemma check {r : ℝ} {p N : ℕ} (v : Levels r F p N) :
    2 * exponent r * log S ≤ log k := by
  have he : 2 * exponent r ≤ log S := by
    linarith only [v.cost,v.bounded,h.first_le,exponent_ge v.dimension]
  have ht : 2 * exponent r ≤ (log S)^2 := he.trans (le_self_pow₀ h.y_one (by decide))
  exact (mul_le_mul_of_nonneg_right ht h.y_pos.le).trans h.cube

lemma width_le {r : ℝ} {p N : ℕ} (v : Levels r F p N) :
    bandWidth r S / 8 ≤ log (S^p) := by
  have he := exponent_ge v.dimension
  rw [bandWidth,log_pow]
  linarith only [mul_le_mul_of_nonneg_right v.cost h.y_pos.le,
    one_le_mul_of_one_le_of_one_le he h.y_one]

lemma cost_le {p : ℕ} (hp : (p:ℝ) ≤ F) : log (S^p)+1 ≤ S := by
  rw [log_pow]
  have h₁ : (p:ℝ) * log S ≤ log S ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hp.trans h.first_le) h.y_pos.le
  have h₂ : (2:ℝ) ≤ log S ^ 2 := by
    linarith only [h.logs,le_self_pow₀ h.y_one (by decide : (2:ℕ) ≠ 0)]
  have h₃ : log S ^ 2 + 1 ≤ log S ^ 4 := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    nlinarith only [h₂]
  exact (add_le_add_left h₁ _).trans (h₃.trans (tower h.positive h.logs))

end Span
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Height
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def height (a L Lr : ℕ) : ℕ :=
  max (a * 100 + 1) ((a + 2) * depth L Lr + 1)

lemma height_pos (a L Lr : ℕ) : 1 ≤ height a L Lr := by unfold height; omega

variable {K D e r y : ℝ} {n a L Lr : ℕ}

lemma height_first (hr : 1 ≤ r) (hk : 2 ≤ K)
    (hn : (2+r+log (2+log K))^(height a L Lr) ≤ log (n:ℝ)) :
    ((2+r)^a)^100 ≤ log (n:ℝ) ∧ r + log (2+log K) ≤ log (n:ℝ) := by
  have hk' := Real.log_nonneg (show 1 ≤ K by linarith only [hk])
  have h₀ := Real.log_nonneg (show 1 ≤ 2 + log K by linarith only [hk'])
  have hx : 1 ≤ 2+r+log (2+log K) := by linarith only [hr,h₀]
  constructor
  · rw [← pow_mul]
    exact ((pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ 2+r)
      (le_add_of_nonneg_right h₀) _).trans
      (pow_le_pow_right₀ hx (by unfold height; omega : a*100 ≤ height a L Lr))).trans hn
  · have h := le_self_pow₀ hx (Nat.ne_of_gt (height_pos a L Lr))
    linarith only [h,hn]

lemma height_second (hr : 1 ≤ r) (hk : 2 ≤ K) (he : 0 < e) (hr' : 1 ≤ e*r)
    (hn : (2+r+log (n:ℝ))^(height a L Lr) ≤ log K) :
    (2*(2+r)^a*log (n:ℝ))^(depth L Lr) ≤ log (K^e) := by
  let X := 2+r+log (n:ℝ)
  have hy := log_natCast_nonneg n
  have hx : 2+r ≤ X := le_add_of_nonneg_right hy
  have ht : 2 ≤ X := by linarith only [hr,hx]
  have hp : 1 ≤ X := by linarith only [ht]
  have hy' : log (n:ℝ) ≤ X := by unfold X; linarith only [hr]
  have h₁ : 2*(2+r)^a*log (n:ℝ) ≤ X^(a+2) := by
    rw [pow_succ,pow_succ']
    exact mul_le_mul (mul_le_mul ht (pow_le_pow_left₀ (by linarith only [hr]) hx _)
      (by positivity) (by linarith only [ht])) hy' hy (by positivity)
  have h₂ : r*(2*(2+r)^a*log (n:ℝ))^(depth L Lr) ≤ log K := by
    calc
      _ ≤ X*(X^(a+2))^(depth L Lr) := by gcongr; linarith only [hx]
      _ = X^((a+2)*depth L Lr+1) := by rw [← pow_mul, pow_succ' X ((a+2)*depth L Lr)]
      _ ≤ X^(height a L Lr) := pow_le_pow_right₀ hp (le_max_right _ _)
      _ ≤ _ := hn
  rw [log_rpow (by linarith only [hk])]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ he.le)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hr'
lemma height_dim {d : ℝ} (hk : 2 ≤ K) (hr : 1 ≤ r)
    (hd : 1 ≤ d) (hb : d ≤ K^r) (hn : r + log (2+log K) ≤ log (n:ℝ)) :
    log d ≤ n := by
  have hk' := log_nonneg (show 1 ≤ K by linarith only [hk])
  have h := log_le_log (zero_lt_one.trans_le hd) hb
  rw [log_rpow (by linarith only [hk])] at h
  have h₀ := log_nonneg (show 1 ≤ 2+log K by linarith only [hk'])
  have hn' : 0 < (n:ℝ) := by
    by_contra! hx
    rw [le_antisymm hx (by positivity),log_zero] at hn
    linarith only [hn,hr,h₀]
  have hr' := zero_lt_one.trans_le hr
  have hv : r * log K ≤ r * (2+log K) := by gcongr; linarith
  apply (h.trans hv).trans
  rw [← log_le_log_iff (by positivity) hn', log_mul hr'.ne' (by positivity)]
  linarith only [log_le_self hr'.le,hn]

lemma quotient_power (hk : 2 ≤ K) (he : 0 < e) :
    (K^e)^(D/e) = K^D := by
  rw [← Real.rpow_mul (by linarith only [hk]),mul_div_cancel₀ _ he.ne']

lemma root_power (hk : 2 ≤ K) (e : ℝ) :
    K^(e/10^5) = (K^e)^(1/100000:ℝ) := by
  rw [← Real.rpow_mul (by linarith only [hk])]
  congr 1
  ring

lemma root_lower (hk : 2 ≤ K) (e : ℝ) :
    ((K^e)^(1/100000:ℝ))^50 = K^(e/2000) := by
  have h : 0 < K := by linarith only [hk]
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul h.le]
  congr 1
  push_cast
  ring

end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Schedule
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

structure Schedule (I : Type) [Fintype I] (C r k F : ℝ) (n p N L Lr : ℕ) : Prop where
  levels : Levels r F p N
  const : 1 ≤ C
  cap : C ≤ F
  first : F^100 ≤ log (n:ℝ)
  second : (2*F*log (n:ℝ))^(depth L Lr) ≤ log k
  positive : 0 < k
  dim : (k^(1/100000:ℝ))^50 ≤ (Fintype.card I:ℝ)
  logdim : log (Fintype.card I:ℝ) ≤ n
  bound : (Fintype.card I:ℝ) ≤ k^r

namespace Schedule
variable {I : Type} [Fintype I] {C r k F : ℝ} {n p N L Lr : ℕ}
    (h : Schedule I C r k F n p N L Lr)
include h

lemma large : 1000 ≤ log (n:ℝ) := by
  have h₀ : 1 ≤ F := by linarith only [h.levels.large]
  have hF := (le_self_pow₀ h₀ (by decide : (100:ℕ) ≠ 0)).trans h.first
  linarith only [hF,h.levels.large]

lemma two : 2 ≤ k := by
  have ht : 2 ≤ 2*F*log (n:ℝ) := by
    have h₀ := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ F by linarith only [h.levels.large])
      (show 1 ≤ log (n:ℝ) by linarith only [h.large])
    linarith only [h₀]
  have hh : 2 ≤ log k := ht.trans ((le_self_pow₀ (by linarith only [ht])
    (show depth L Lr ≠ 0 by unfold depth; omega)).trans h.second)
  exact hh.trans (log_le_self h.positive.le)

lemma d_one : 1 ≤ (Fintype.card I:ℝ) :=
  (one_le_pow₀ (Real.one_le_rpow (by linarith only [h.two]) (by norm_num))).trans h.dim

lemma index {t : ℕ} (ht : t ≤ N) : ((jump stride ^ t : ℕ):ℝ) ≤ F :=
  (Nat.cast_le.mpr (Nat.pow_le_pow_right (jump_pos stride) ht)).trans h.levels.index

lemma scale {i : ℕ} (hi : 1 ≤ i) : (n:ℝ) ≤ (((100*n)^i:ℕ):ℝ) := by
  have hn : (1:ℝ) ≤ n := by linarith only [h.large,log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact (show (n:ℝ) ≤ 100*n by linarith only [hn]).trans
    (le_self_pow₀ (by linarith only [hn]) (by omega))

lemma span {t : ℕ} (ht : t ≤ N) :
    Span (((100*n)^(jump stride ^ t):ℕ):ℝ) k F L Lr := by
  have hi := Nat.one_le_pow t _ (jump_pos stride)
  have hy := log_power h.large hi
  have hn : (1000:ℝ) ≤ n := by exact_mod_cast large_nat h.large
  refine ⟨hn.trans (h.scale hi),h.levels.large,h.first.trans hy.1,h.two,?_⟩
  apply le_trans _ h.second
  apply pow_le_pow_left₀ (log_natCast_nonneg _)
  apply hy.2.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.index ht) (by norm_num))
    (log_natCast_nonneg _)

lemma size {t : ℕ} (ht : t ≤ N) :
    Size I r k (((100*n)^(jump stride ^ t):ℕ):ℝ) := by
  have b := h.span ht
  exact ⟨h.levels.dimension,h.two,by linarith only [b.scale],
    h.logdim.trans (h.scale (Nat.one_le_pow t _ (jump_pos _))),h.bound,b.check h.levels⟩

end Schedule
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Start
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

variable {I : Type} [Fintype I] {C D K e : ℝ} {n p N L Lr : ℕ}

set_option maxRecDepth 65536 in
theorem schedule (hK : 2 ≤ K) (hD : 1 ≤ D) (he : 0 < e) (he' : e ≤ 1/10)
    (hC : 1 ≤ C)
    (hn : (2+D/e+log (2+log K))^(height (degree C) L Lr) ≤ log (n:ℝ))
    (hk : (2+D/e+log (n:ℝ))^(height (degree C) L Lr) ≤ log K)
    (hd : K^(e/2000) ≤ (Fintype.card I:ℝ)) (hd' : (Fintype.card I:ℝ) ≤ K^D) :
    let r := D/e
    ∃ p N, Schedule I C r (K^e) ((2+r)^(degree C)) n p N L Lr := by
  intro r
  have hK₁ : 1 ≤ K := by linarith only [hK]
  have hK₀ : 0 < K := by linarith only [hK]
  have hr' : D ≤ r := le_div_self (by linarith only [hD]) he (by linarith only [he'])
  have hr := hD.trans hr'
  obtain ⟨hb,p,N,v⟩ := levels hr C
  obtain ⟨hf,hg⟩ := height_first hr hK hn
  have hh : 1 ≤ e*r := by unfold r; rwa [mul_div_cancel₀ _ he.ne']
  refine ⟨p,N,v,hC,hb,hf,height_second hr hK he hh hk,by positivity,?_,?_,?_⟩
  · rw [root_lower hK]
    exact hd
  · have hd₁ := (Real.one_le_rpow hK₁ (by positivity)).trans hd
    exact height_dim hK hr hd₁ (hd'.trans (rpow_le_rpow_of_exponent_le hK₁ hr')) hg
  · unfold r
    rw [quotient_power hK he]
    exact hd'
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Soft
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def allowance (S : ℝ) (t : ℕ) := S^(slope t/10000)

lemma slope_split {u t : ℕ} (hu : 2 ≤ u) (hl : slope t ≤ 10^6 * u) :
    (200:ℝ) * u * ((jump stride ^ t:ℕ):ℝ) ≤ (u:ℝ)^1200 := by
  have h₂ : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hc : (200:ℝ)*(10^6:ℝ)^50 ≤ (u:ℝ)^1149 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) h₂ 1149)
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1020 ≤ 1149))
    rw [show 1020 = 20*51 from rfl,pow_mul]
    norm_num
  have hi := (index_slope t).trans (pow_le_pow_left₀ (zero_le_one.trans (slope_one _)) hl 50)
  calc
    _ ≤ (200:ℝ)*u*(10^6*u:ℝ)^50 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 200*(10^6:ℝ)^50 * (u:ℝ)^51 := by rw [mul_pow,pow_succ (u:ℝ) 50]; ring
    _ ≤ (u:ℝ)^1149 * (u:ℝ)^51 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := (pow_add _ 1149 51).symm

lemma soft_choice {n t u : ℕ} {S : ℝ} (hn : 1000 ≤ log (n:ℝ)) (hu : 2 ≤ u)
    (hs : 1000 ≤ S) (hs' : log S ≤ 2*((jump stride ^ t:ℕ):ℝ)*log (n:ℝ)) :
    S^(100*u) ≤ allowance S t * (n:ℝ)^(u^1200) := by
  have hn' : (1:ℝ) ≤ n := by linarith only [hn,log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  have hs'': 1 ≤ S := by linarith only [hs]
  have hn₀ := zero_lt_one.trans_le hn'
  have hs₀ := zero_lt_one.trans_le hs''
  rcases le_total (10^6 * (u:ℝ)) (slope t) with h|h
  · apply le_trans _ (le_mul_of_one_le_right (by unfold allowance; positivity) (one_le_pow₀ hn'))
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hs'' (by push_cast; linarith only [h])
  · have hv : 1 ≤ allowance S t := one_le_rpow hs'' (by linarith only [slope_one t])
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hv)
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_right (slope_split hu h) (Real.log_natCast_nonneg n)]
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Payment
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

namespace Span

variable {S k F r : ℝ} {L Lr p N : ℕ} (h : Span S k F L Lr) (v : Levels r F p N)
include h

lemma generous (t : ℕ) : (log S)^4 ≤ allowance S t := by
  have hs := h.positive
  have hy := h.y_pos
  rw [allowance,← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hs]
  push_cast
  linarith only [tower_aux h.logs,mul_le_mul_of_nonneg_right (slope_one t) hy.le]

include v

lemma mean_bound (t : ℕ) : 2*(meanLimit r S+1) ≤ allowance S t := by
  have he : exponent r ≤ log S := by
    linarith only [v.cost,v.bounded,h.first_le,exponent_ge v.dimension]
  have hx : 100 ≤ (log S)^2 := by
    linarith only [h.logs,le_self_pow₀ h.y_one (by decide : (2:ℕ) ≠ 0)]
  apply le_trans _ (h.generous t)
  rw [meanLimit,show 4 = 2*2 from rfl,pow_mul]
  nlinarith only [hx,mul_le_mul_of_nonneg_right he h.y_pos.le]

lemma fee (t : ℕ) :
    bandWidth r S/8 + 1 ≤ allowance S t ∧ (p:ℝ) ≤ allowance S t := by
  have hh := h.mean_bound v t
  have hp := v.bounded.trans h.first_le
  refine ⟨?_,(hp.trans (le_self_pow₀ h.y_one (by decide))).trans (h.generous t)⟩
  rw [meanLimit] at hh
  rw [bandWidth]
  linarith only [hh,one_le_mul_of_one_le_of_one_le (exponent_ge v.dimension) h.y_one]

lemma payment (t : ℕ) :
    2*toll S (allowance S t) + 2*(log (2*(meanLimit r S+1))+7) ≤
      (1+slope t/1000)*log S := by
  have hs := h.positive
  have hy := h.y_pos
  have he := exponent_ge v.dimension
  have h₁ : 0 < 2*(meanLimit r S+1) := by unfold meanLimit; positivity
  have hl := log_le_log h₁ (h.mean_bound v t)
  have hz : 0 < allowance S t := by unfold allowance; positivity
  rw [toll,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_sqrt hs.le,log_pow]
  rw [allowance,log_rpow hs] at hl ⊢
  push_cast
  linarith only [hl,h.logs,log_le_self (by norm_num : (0:ℝ) ≤ 10),
    mul_le_mul_of_nonneg_right (slope_one t) hy.le]

end Span
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Length
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

namespace Span
variable {S k F : ℝ} {L Lr : ℕ} (h : Span S k F L Lr)
include h

lemma long {j : ℕ} (hj : stride ≤ j) :
    (5000*S*S^1000)^10 ≤ S^j := by
  have h₁ : 1 ≤ S := by linarith only [h.scale]
  have h₂ : 5000 ≤ S^2 := by nlinarith only [h.scale]
  calc
    _ ≤ (S^2 * S * S^1000)^10 := by gcongr
    _ = S^((2+1+1000)*10) := by rw [← pow_succ,← pow_add,← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold stride at hj; omega)

lemma short {j : ℕ} (hj : j < jump stride) :
    S^j ≤ k^(1/100000:ℝ) := by
  apply h.fits
  have hj' : (j:ℝ) ≤ 20001000 := by
    exact_mod_cast (show j ≤ 20001000 by unfold jump stride at hj; omega)
  linarith only [hj',h.f_one]

end Span

lemma power_swap (n i j : ℕ) :
    (((100*n)^(j*i):ℕ):ℝ) = (((100*n)^i:ℕ):ℝ)^j := by
  rw [Nat.mul_comm j i,pow_mul,Nat.cast_pow]
end LogRank.TangentArity.Cut
end

-- LogRank.TangentCuts.Frame
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

structure Frame where
  m : ℕ
  j : ℕ
  p : ℕ
  L : ℕ
  Lr : ℕ
  S : ℝ
  k : ℝ
  C : ℝ
  r : ℝ
  F : ℝ
  d : ℝ
  hm : 1 ≤ m
  hm' : (m:ℝ)+1 ≤ S
  hp : 2 ≤ p
  hj : 1 ≤ j
  hj' : j ≤ 2*p
  hC : 1 ≤ C
  hC' : C ≤ F
  hr : 1 ≤ r
  hr' : r ≤ F
  hp' : (p:ℝ) ≤ F
  hF : 10^20 ≤ F
  hF' : F^100 ≤ log S
  hS : 1000 ≤ S
  hk : 2 ≤ k
  hk' : (log S)^(100*(L+Lr+1)) ≤ log k
  hd : 1 ≤ d
  hd' : log d ≤ S
  dim : d ≤ k^r

namespace Frame
variable (a : Frame)

def T := log a.S
def D := 16*(2*a.p+1)*a.r
def P := a.S^a.p
def X := a.P^(10000*exponent a.D)
def δ := 1/a.P^1000
def q := a.k^(1/100000:ℝ)
def b := a.X^5/a.d^a.j
def c := a.d/(a.X^5*a.d^a.j)
def t := a.X^10/a.d
def rows := a.d^a.j*a.P^2/a.d
def w := ⌈a.S^3⌉₊

lemma k1 : 1 ≤ a.k := by linarith only [a.hk]
lemma k0 : 0 < a.k := zero_lt_one.trans_le a.k1
lemma d0 : 0 < a.d := zero_lt_one.trans_le a.hd
lemma S1 : 1 ≤ a.S := by linarith only [a.hS]
lemma S0 : 0 < a.S := zero_lt_one.trans_le a.S1
lemma F1 : 1 ≤ a.F := by linarith only [a.hF]
lemma F0 : 0 < a.F := zero_lt_one.trans_le a.F1
lemma FT : a.F ≤ a.T := (le_self_pow₀ a.F1 (by decide : 100 ≠ 0)).trans a.hF'
lemma T1 : 1 ≤ a.T := a.F1.trans a.FT
lemma T0 : 0 < a.T := a.F0.trans_le a.FT
lemma Tbig : 10^20 ≤ a.T := a.hF.trans a.FT
lemma p2 : (2:ℝ) ≤ a.p := by exact_mod_cast a.hp
lemma j1 : (1:ℝ) ≤ a.j := by exact_mod_cast a.hj
lemma j2 : (a.j:ℝ) ≤ 2*a.p := by exact_mod_cast a.hj'

lemma d_order : a.r*(a.j+1) ≤ (1/16:ℝ)*a.D := by
  rw [D,show 1/16*(16*(2*(a.p:ℝ)+1)*a.r) = a.r*(2*a.p+1) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [a.j2]) (zero_le_one.trans a.hr)

lemma d_raw : a.r ≤ (1/16:ℝ)*a.D :=
  (le_mul_of_one_le_right (zero_le_one.trans a.hr) (by simp)).trans a.d_order

lemma D1 : 1 ≤ a.D := by linarith only [a.hr,a.d_raw]
lemma D0 : 0 < a.D := zero_lt_one.trans_le a.D1

lemma D_up : a.D ≤ a.F^3 := by
  have h₁ : 16*(2*(a.p:ℝ)+1) ≤ a.F^2 := by
    nlinarith only [a.hp',a.hF,mul_le_mul_of_nonneg_right (show 50 ≤ a.F by
      linarith only [a.hF]) a.F0.le]
  rw [D,pow_succ]
  exact mul_le_mul h₁ a.hr' (zero_le_one.trans a.hr) (sq_nonneg _)

lemma D_plus : a.D+1 ≤ a.F^4 := by
  rw [pow_succ]
  linarith only [a.D_up,one_le_pow₀ (n:=3) a.F1,
    mul_le_mul_of_nonneg_right (show 2 ≤ a.F by linarith only [a.hF]) (pow_nonneg a.F0.le 3)]

lemma exp1 : 1 ≤ exponent a.D := by
  unfold exponent
  exact one_le_pow₀ (by linarith only [a.D1])

lemma exp0 : 0 < exponent a.D := zero_lt_one.trans_le a.exp1

lemma exp_up : exponent a.D ≤ a.T := by
  refine le_trans ?_ ((pow_le_pow_right₀ a.F1 (by decide : 5*6 ≤ 100)).trans a.hF')
  rw [pow_mul]
  unfold exponent
  refine pow_le_pow_left₀ (by have := a.D1; positivity) ?_ _
  rw [pow_succ' a.F 4]
  exact mul_le_mul (by linarith only [a.hF]) a.D_plus (by linarith only [a.D1]) a.F0.le

lemma D_up_T : a.D ≤ a.T :=
  a.D_up.trans ((pow_le_pow_right₀ a.F1 (by decide : 3 ≤ 100)).trans a.hF')

lemma j_up_T : (a.j:ℝ) ≤ a.T := by
  refine le_trans ?_ ((pow_le_pow_right₀ a.F1 (by decide : 2 ≤ 100)).trans a.hF')
  nlinarith only [a.j2,a.hp',mul_le_mul_of_nonneg_right
    (show 2 ≤ a.F by linarith only [a.hF]) a.F0.le]

lemma k_pow {n : ℕ} (hn : n ≤ 100*(a.L+a.Lr+1)) : a.T^n ≤ log a.k :=
  (pow_le_pow_right₀ a.T1 hn).trans a.hk'

lemma Tk : a.T ≤ log a.k := (le_self_pow₀ a.T1 (by decide : 2 ≠ 0)).trans (a.k_pow (by omega))
lemma large : 384 ≤ log a.k := by linarith only [a.Tbig,a.Tk]

end Frame
end LogRank.TangentArity.Cut
end

-- LogRank.TangentCuts.Scale
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma SP : a.S ≤ a.P := le_self_pow₀ a.S1 (by have := a.hp; omega)
lemma P1 : 1 ≤ a.P := a.S1.trans a.SP
lemma P0 : 0 < a.P := zero_lt_one.trans_le a.P1
lemma P_big : 1000 ≤ a.P := a.hS.trans a.SP
lemma P_X {n : ℕ} (hn : n ≤ 10000) : a.P^n ≤ a.X := by
  rw [X,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le a.P1 (by
    have h : (n:ℝ) ≤ 10000 := by exact_mod_cast hn
    linarith only [a.exp1,h])
lemma PX : a.P ≤ a.X := by simpa using a.P_X (n := 1) (by decide)
lemma X1 : 1 ≤ a.X := a.P1.trans a.PX
lemma X0 : 0 < a.X := zero_lt_one.trans_le a.X1
lemma X_big : 1000 ≤ a.X := a.P_big.trans a.PX
lemma SX : a.S ≤ a.X := a.SP.trans a.PX
set_option maxRecDepth 65536 in
lemma δ0 : 0 < a.δ := one_div_pos.mpr (pow_pos a.P0 _)
lemma δ2 : a.δ^2 = 1/a.P^2000 := by rw [δ,div_pow,one_pow,← pow_mul]
lemma δ4 : a.δ^4 = 1/a.P^4000 := by rw [δ,div_pow,one_pow,← pow_mul]
set_option maxRecDepth 65536 in
lemma δ4_low : 1/a.X ≤ a.δ^4 := by
  rw [a.δ4]
  exact one_div_le_one_div_of_le (pow_pos a.P0 _) (a.P_X (by decide))

lemma lower : (2*(a.m:ℝ))^(exponent a.D) ≤ a.X := by
  have h : 2*(a.m:ℝ) ≤ a.P := by
    refine le_trans ?_ (pow_le_pow_right₀ a.S1 a.hp)
    nlinarith only [a.hm',a.hS,sq_nonneg (a.S-1)]
  exact (rpow_le_rpow (by positivity) h a.exp0.le).trans
    (rpow_le_rpow_of_exponent_le a.P1 (by linarith only [a.exp1] :
      exponent a.D ≤ 10000*exponent a.D))

lemma threshold : (a.P^2)^2 * a.X^(-rate a.D) < a.δ^4 := by
  have he : 10000*exponent a.D * (-rate a.D) = -1000000 := by
    have h := a.exp0
    unfold rate
    field_simp
    ring
  rw [X,← rpow_mul a.P0.le,he,rpow_neg a.P0.le,a.δ4,← pow_mul,
    ← rpow_natCast,← rpow_natCast a.P 4000,← rpow_neg a.P0.le,one_div,
    ← rpow_neg a.P0.le,← rpow_add a.P0]
  exact rpow_lt_rpow_of_exponent_lt (by linarith only [a.P_big]) (by norm_num)

lemma logP : log a.P ≤ a.T^2 := by
  rw [P,log_pow,sq]
  exact mul_le_mul_of_nonneg_right (a.hp'.trans a.FT) a.T0.le

lemma logX : log a.X ≤ a.T^4 := by
  rw [X,log_rpow a.P0,show a.T^4 = a.T*a.T*a.T^2 by ring]
  exact mul_le_mul (mul_le_mul (by linarith only [a.Tbig]) a.exp_up a.exp0.le a.T0.le)
    a.logP (log_nonneg a.P1) (by have h := a.T0; positivity)

lemma Xq : a.X ≤ a.q := by
  rw [q,← log_le_log_iff a.X0 (rpow_pos_of_pos a.k0 _),log_rpow a.k0]
  have h : 100000*a.T^4 ≤ log a.k := by
    refine le_trans ?_ (a.k_pow (n := 5) (by omega))
    rw [pow_succ' _ 4]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.Tbig]) (by have h := a.T0; positivity)
  linarith only [h,a.logX]

lemma q1 : 1 ≤ a.q := a.X1.trans a.Xq
lemma q0 : 0 < a.q := zero_lt_one.trans_le a.q1
lemma X_budget : a.X ≤ (a.k^(1/16:ℝ))^(4*(a.D+1)) := by
  rw [← rpow_mul a.k0.le]
  refine a.Xq.trans (rpow_le_rpow_of_exponent_le a.k1 ?_)
  linarith only [a.D1]

set_option maxRecDepth 65536 in
lemma X_small : a.k^(-(1/6:ℝ)) ≤ 1/a.X^100 := by
  rw [rpow_neg a.k0.le,← one_div]
  refine one_div_le_one_div_of_le (pow_pos a.X0 _)
    ((pow_le_pow_left₀ a.X0.le a.Xq _).trans ?_)
  rw [q,← rpow_mul_natCast a.k0.le]
  exact rpow_le_rpow_of_exponent_le a.k1 (by norm_num)

lemma compare : exponent a.D ≤ log (a.k^(1/16:ℝ)) := by
  rw [log_rpow a.k0]
  have h := (mul_le_mul_of_nonneg_right (by linarith only [a.Tbig] : 16 ≤ a.T) a.T0.le)
  rw [← sq] at h
  linarith only [a.exp_up,h,a.k_pow (n:=2) (by omega)]

end LogRank.TangentArity.Cut.Frame
end

-- LogRank.TangentCuts.Error
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma X_mono {n m : ℕ} (h : n ≤ m) : a.X^n ≤ a.X^m := pow_le_pow_right₀ a.X1 h

lemma X_boost {c : ℝ} (hc : c ≤ 1000) (n : ℕ) : c*a.X^n ≤ a.X^(n+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hc.trans a.X_big) (pow_nonneg a.X0.le _)

lemma error :
    a.c*(a.rows*a.P^2) + a.P^6*(2*a.k^(-(1/6:ℝ))) ≤
      a.δ^2 * ((a.P^2)^2*(1/a.X)) := by
  have hd := a.d0
  have hx := a.X0
  have hp := a.P0
  have h₁ : a.c*(a.rows*a.P^2) = a.P^4/a.X^5 := by
    unfold c rows
    field_simp
  have h₂ : a.P^6*(2*a.k^(-(1/6:ℝ))) ≤ a.P^4/a.X^5 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.X_small
      (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg hp.le 6)).trans ?_
    have h : 2*a.P^2 ≤ a.X^95 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le a.PX _) (by norm_num)).trans
        ((a.X_boost (by norm_num) 2).trans (a.X_mono (by decide)))
    field_simp
    linarith only [h]
  rw [h₁,a.δ2]
  refine (add_le_add le_rfl h₂).trans ?_
  have hl : 2*a.P^2000 ≤ a.X^4 := by
    refine (mul_le_mul_of_nonneg_left (a.P_X (by decide)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    simpa using (a.X_boost (by norm_num : (2:ℝ) ≤ 1000) 1).trans (a.X_mono (by decide : 2 ≤ 4))
  rw [← two_mul]
  field_simp
  linarith only [hl]

lemma precision : a.P^2 * (8*(1/a.X)^2) ≤ a.δ^2/4 := by
  have hx := a.X0
  have hp := a.P0
  have hl : 32*a.P^2002 ≤ a.X^2 := by
    refine (mul_le_mul_of_nonneg_left (a.P_X (by decide)) (by norm_num : (0:ℝ) ≤ 32)).trans ?_
    simpa using a.X_boost (by norm_num : (32:ℝ) ≤ 1000) 1
  rw [a.δ2]
  field_simp
  linarith only [hl]

lemma front : 0 < a.c := by
  have hd := a.d0
  have hx := a.X0
  unfold c
  positivity

lemma row_nn : 0 ≤ a.rows := by
  have hd := a.d0
  unfold rows
  positivity

lemma row_eq : a.d^a.j*a.P^2 ≤ a.rows*a.d := by
  rw [rows,div_mul_cancel₀ _ a.d0.ne']

lemma bc : a.b = a.c*a.t := by
  have hd := a.d0
  have hx := a.X0
  unfold b c t
  field_simp

lemma b_nn : 0 ≤ a.b := by
  have hd := a.d0
  have hx := a.X0
  unfold b
  positivity

lemma t_nn : 0 ≤ a.t := by
  have hd := a.d0
  unfold t
  positivity

lemma one : a.j = 1 → a.P^2 ≤ a.c * a.q^25 := by
  intro hj
  have hd := a.d0
  have hx := a.X0
  have hp := a.P0
  rw [c,hj,pow_one]
  have h : a.P^2*a.X^5 ≤ a.q^25 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le a.PX _) (pow_nonneg hx.le _)).trans ?_
    rw [← pow_add]
    exact (a.X_mono (by decide : 2+5 ≤ 25)).trans (pow_le_pow_left₀ hx.le a.Xq _)
  field_simp
  linarith only [h]

lemma scale : a.d*a.t ≤ (a.X^10)^2 := by
  rw [t,mul_div_cancel₀ _ a.d0.ne',← pow_mul]
  exact a.X_mono (by decide)

lemma full : a.d*(a.P^2*a.t) ≤ (a.X^10)^2 := by
  rw [mul_left_comm,t,mul_div_cancel₀ _ a.d0.ne',← pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.P0.le a.PX _) (pow_nonneg a.X0.le _)).trans ?_
  rw [← pow_add]
  exact a.X_mono (by decide)

end LogRank.TangentArity.Cut.Frame
end

-- LogRank.TangentCuts.Rooms
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma room {n : ℕ} {f : ℝ} (hf : 0 ≤ f) (hu : f ≤ 100*a.T^4) (hn : n ≤ a.L+a.Lr) :
    f^n ≤ log a.k := by
  have ht := a.T0
  have h : f ≤ a.T^5 := by
    rw [pow_succ']
    exact hu.trans (mul_le_mul_of_nonneg_right
      (by linarith only [a.Tbig]) (pow_nonneg ht.le 4))
  refine (pow_le_pow_left₀ hf h n).trans ?_
  rw [← pow_mul]
  exact a.k_pow (by omega)

lemma room_reg : RegBudget a.k a.D (1/16) (1/8) 1 a.Lr := by
  refine ⟨a.hk,a.D1,by norm_num,by norm_num,by norm_num,?_⟩
  have hd := a.D0
  have h₁ : 0 ≤ log (2+1:ℝ) := log_nonneg (by norm_num)
  have h₂ : 0 ≤ log (2*a.D) := log_nonneg (by linarith only [a.D1])
  have h₃ : 0 < (1:ℝ)/8-1/16 := by norm_num
  refine a.room (by positivity) ?_ (by omega)
  rw [show (1:ℝ)/(1/8-1/16) = 16 by norm_num]
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2+1),
    log_le_self (by positivity : 0 ≤ 2*a.D),a.D_up_T,one_le_pow₀ (n:=4) a.T1,
    le_self_pow₀ a.T1 (by decide : 4 ≠ 0)]

lemma room_many :
    (2+a.D+a.j+1+log (2/(1/a.X)))^a.L ≤ log a.k := by
  have hd := a.D0
  have hx := a.X0
  rw [one_div,div_inv_eq_mul]
  have h₁ : 0 ≤ log (2*a.X) := log_nonneg (by linarith only [a.X1])
  refine a.room (by positivity) ?_ (by omega)
  rw [log_mul (by norm_num) hx.ne']
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2),a.D_up_T,a.j_up_T,a.logX,
    one_le_pow₀ (n:=4) a.T1,le_self_pow₀ a.T1 (by decide : 4 ≠ 0)]

lemma room_pencil :
    (2+a.D+1+log (2*a.X^10))^a.L ≤ log a.k := by
  have hd := a.D0
  have hx := a.X0
  have h₁ : 0 ≤ log (2*a.X^10) := log_nonneg (by linarith only [one_le_pow₀ (n:=10) a.X1])
  refine a.room (by positivity) ?_ (by omega)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2),a.D_up_T,a.logX,
    one_le_pow₀ (n:=4) a.T1,le_self_pow₀ a.T1 (by decide : 4 ≠ 0)]

lemma mult : 10*multiplier a.C a.D 1 ≤ a.S := by
  have h : a.C*(a.D+1) ≤ a.F^5 := by
    rw [pow_succ' a.F 4]
    exact mul_le_mul a.hC' a.D_plus (by linarith only [a.D1]) a.F0.le
  have hF : 10*a.F^5 ≤ a.T := by
    refine le_trans ?_ ((pow_le_pow_right₀ a.F1 (by decide : 6 ≤ 100)).trans a.hF')
    rw [pow_succ' a.F 5]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.hF]) (pow_nonneg a.F0.le 5)
  unfold multiplier
  rw [div_one,← log_le_log_iff (by positivity) a.S0,log_mul (by norm_num)
    (exp_pos _).ne',log_exp]
  change log 10 + a.C*(a.D+1) ≤ a.T
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10),h,hF,a.Tbig]

lemma loss : a.d * exp (-(a.k^(1/2:ℝ))) ≤ 1 := by
  have hs : a.S ≤ a.k^(1/2:ℝ) :=
    a.SX.trans (a.Xq.trans (rpow_le_rpow_of_exponent_le a.k1 (by norm_num)))
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp a.d0]
  exact a.hd'.trans hs

lemma multiplier_cost :
    (2*multiplier a.C a.D 1)^2 + a.d*exp (-(a.k^(1/2:ℝ))) ≤ a.S^(4*a.j) := by
  have hp : 0 < multiplier a.C a.D 1 := exp_pos _
  refine le_trans ?_ (pow_le_pow_right₀ a.S1
    (show 2 ≤ 4*a.j by have := a.hj; omega))
  have h : (2*multiplier a.C a.D 1)^2 ≤ (a.S/2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hp,a.mult]) _
  linarith only [h,a.loss,pow_le_pow_left₀ (by norm_num) a.hS 2]

lemma coeff_cost : a.P^2 * (gain a.C a.D a.j / a.d^a.j) ≤ a.b/2 := by
  have hp := a.P0
  have hx := a.X0
  have hd := a.d0
  have hs := a.S0
  have h : (multiplier a.C a.D 1)^(2*a.j) * 2^a.j ≤ a.P^6 := by
    have hm : 0 < multiplier a.C a.D 1 := exp_pos _
    refine (mul_le_mul (pow_le_pow_left₀ hm.le (by linarith only [a.mult,hm] :
      multiplier a.C a.D 1 ≤ a.S) _) (pow_le_pow_left₀
      (by norm_num) (by linarith only [a.hS] : 2 ≤ a.S) _) (by positivity)
      (by positivity)).trans ?_
    rw [P,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ a.S1 (by have := a.hj'; omega)
  have ht : gain a.C a.D a.j ≤ 9*a.P^6 := by
    unfold gain coeff
    linarith only [h,one_le_pow₀ (n:=6) a.P1]
  have hq : 2*a.P^2 * gain a.C a.D a.j ≤ a.X^5 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*a.P^2)).trans ?_
    rw [show 2*a.P^2*(9*a.P^6) = 18*a.P^8 by ring]
    refine (mul_le_mul_of_nonneg_left (a.P_X (by decide)) (by norm_num : (0:ℝ) ≤ 18)).trans ?_
    simpa using (a.X_boost (by norm_num : (18:ℝ) ≤ 1000) 1).trans (a.X_mono (by decide : 2 ≤ 5))
  unfold b
  field_simp
  linarith only [hq]

end LogRank.TangentArity.Cut.Frame
end

-- LogRank.TangentCuts.Dimension
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma d_pow (n : ℕ) : a.d^n ≤ a.k^(a.r*n) := by
  rw [rpow_mul_natCast a.k0.le]
  exact pow_le_pow_left₀ a.d0.le a.dim _

lemma both : a.d*a.d^a.j ≤ a.k^(1/16*a.D) := by
  rw [← pow_succ']
  refine (a.d_pow _).trans (rpow_le_rpow_of_exponent_le a.k1 ?_)
  simpa only [Nat.cast_add,Nat.cast_one] using a.d_order

lemma both_full : a.d*a.d^a.j ≤ a.k^a.D :=
  a.both.trans (rpow_le_rpow_of_exponent_le a.k1 (by linarith only [a.D1]))

lemma outputs : a.d^a.j ≤ a.k^a.D :=
  (le_mul_of_one_le_left (pow_nonneg a.d0.le a.j) a.hd).trans a.both_full

lemma right : a.d^a.m ≤ (a.k^(1/16:ℝ))^(a.D*a.m) := by
  rw [← rpow_mul a.k0.le,← mul_assoc]
  exact (a.d_pow _).trans (rpow_le_rpow_of_exponent_le a.k1
    (mul_le_mul_of_nonneg_right a.d_raw (Nat.cast_nonneg _)))

variable {I W : Type} [Fintype I] [Fintype W]
  (hi : (Fintype.card I:ℝ) = a.d) (hw : Fintype.card W = Fintype.card I ^ a.j)

include hi in
lemma many : ManyParams I a.j a.k a.D (1/a.X) a.L := by
  refine ⟨a.hk,a.D1,one_div_pos.mpr a.X0,
    (one_div_le_one_div_of_le zero_lt_one a.X1).trans (by norm_num),a.room_many,?_⟩
  rw [hi]
  exact a.outputs

include hi hw in
set_option maxRecDepth 65536 in
lemma low :
    LowParams (Fin a.m → I) (I × W) a.k a.P a.c a.rows a.δ a.X a.D a.Lr a.m := by
  refine ⟨a.room_reg,a.large,a.hm,?_,?_,a.compare,a.lower,a.X_budget,
    a.error,a.threshold,a.P0,a.δ0,a.front.le,a.row_nn⟩
  · rw [Fintype.card_prod,hw,Nat.cast_mul,Nat.cast_pow,hi,← rpow_mul a.k0.le]
    exact a.both
  · rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hi]
    exact a.right

include hi hw in
lemma pencil :
    PencilParams I W a.d a.k a.t a.D (a.X^10) a.L := by
  refine ⟨a.hk,a.D1,?_,a.room_pencil,?_,?_,?_,a.scale,a.d0.le⟩
  · exact (by linarith only [a.X_big] : 4 ≤ a.X).trans (le_self_pow₀ a.X1 (by decide))
  · rw [hi]
    exact (le_mul_of_one_le_right a.d0.le (one_le_pow₀ a.hd)).trans a.both_full
  · rw [Fintype.card_prod,hw,Nat.cast_mul,Nat.cast_pow,hi]
    exact a.both_full
  · rw [hw,Nat.cast_pow,hi]
    exact a.outputs

end LogRank.TangentArity.Cut.Frame
end

-- LogRank.TangentCuts.Gram
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma w_low : a.S^3 ≤ (a.w:ℝ) := Nat.le_ceil _

lemma w_pos : 1 ≤ a.w :=
  by exact_mod_cast ((one_le_pow₀ a.S1).trans a.w_low)

lemma w_high : (a.w:ℝ) ≤ 2*a.X^3 := by
  refine (Nat.ceil_lt_add_one (pow_nonneg a.S0.le 3)).le.trans ?_
  linarith only [pow_le_pow_left₀ a.S0.le a.SX 3,one_le_pow₀ (n:=3) a.X1]

lemma w_dim : a.d^a.m + a.d^a.m ≤ 4^a.w := by
  have hd := a.d0
  have hs := a.S0
  have h₁ : 1 ≤ log (4:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith only [exp_one_lt_three]
  have h₂ : (a.m:ℝ) * log a.d ≤ a.S^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [a.hm']) a.hd' (log_nonneg a.hd) hs.le
  have h₃ : 2 + a.S^2 ≤ a.S^3 := by
    rw [pow_succ' a.S 2]
    linarith only [mul_le_mul_of_nonneg_right a.hS (sq_nonneg a.S),one_le_pow₀ (n:=2) a.S1]
  rw [← two_mul,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  exact ((add_le_add (log_le_self (by norm_num)) h₂).trans h₃).trans
    (a.w_low.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁))

set_option maxRecDepth 65536 in
lemma w_error : 128*(a.w:ℝ)*((a.X^10)^2)^2*a.k^(-(1/6:ℝ)) < a.δ^4 := by
  have hx := a.X0
  have hk := a.k0
  refine lt_of_lt_of_le ?_ a.δ4_low
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a.w_high (by norm_num : (0:ℝ) ≤ 128))
    (by positivity : 0 ≤ ((a.X^10)^2)^2)) a.X_small (by positivity) (by positivity)) ?_
  have h : (256:ℝ) < a.X^56 := by
    exact lt_of_lt_of_le (by linarith only [a.X_big] : (256:ℝ) < a.X)
      (le_self_pow₀ a.X1 (by decide))
  field_simp
  linarith only [h]

set_option maxRecDepth 65536 in
lemma gram {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) = a.d) :
    GramParams (Fin a.m → I) a.k (a.X^10) a.δ a.w := by
  refine ⟨a.hk,a.large,pow_pos a.X0 _,a.w_pos,?_,a.w_error⟩
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hi]
  exact a.w_dim

end LogRank.TangentArity.Cut.Frame
end

-- LogRank.TangentCuts.Main
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

theorem Frame.budget (a : Frame) {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) = a.d) :
    CutBudget I a.m a.j a.S a.k a.q a.C a.P a.δ a.L a.Lr := by
  unfold CutBudget
  dsimp only
  rw [hi]
  intro W _ hw
  exact ⟨a.b,a.c,a.t,a.rows,a.X,a.D,a.D,a.X^10,1/a.X,a.X^10,a.w,
    a.many hi,a.coeff_cost,a.precision,a.b_nn,a.front,a.t_nn,a.bc.le,a.row_eq,
    a.low hi hw,a.one,a.pencil hi hw,a.multiplier_cost,a.full,a.gram hi⟩

theorem cut_budget : CutStatement := by
  intro I _ m j p L Lr S k C r F hm hm' hp hj hj' hC hC' hr hr' hp' hF hF' hS hk hk' hd hd' dim
  let a : Frame := ⟨m,j,p,L,Lr,S,k,C,r,F,Fintype.card I,hm,hm',hp,hj,hj',
    hC,hC',hr,hr',hp',hF,hF',hS,hk,hk',hd,hd',dim⟩
  rw [Nat.mul_comm 1000 p,pow_mul]
  exact a.budget (I := I) rfl

end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Budget
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

namespace Schedule
variable {I : Type} [Fintype I] {C r k F : ℝ} {n p N L Lr : ℕ}
    (h : Schedule I C r k F n p N L Lr)
include h

theorem budget {t j m : ℕ} (ht : t ≤ N) (hj : stride ≤ j) (hj' : j < jump stride)
    (hm : 0 < m) (hm' : m < (100*n)^(jump stride ^ t)) :
    let i := jump stride ^ t
    let S := (((100*n)^i:ℕ):ℝ)
    Budget I m ((100*n)^(j*i)) p 1200 n S k (k^(1/100000:ℝ)) C r (allowance S t) L Lr := by
  intro i S
  have v := h.levels
  have w := h.span ht
  have hp := (h.size ht).logdim
  have ha : (m:ℝ)+1 ≤ S := by
    unfold S
    exact_mod_cast (show m+1 ≤ (100*n)^i from hm')
  have hy := (log_power h.large (Nat.one_le_pow t _ (jump_pos stride))).2
  have hf := w.fee v t
  have he := exponent_ge v.dimension
  have h₀ : 0 < log S := w.y_pos
  refine ⟨w.scale,ha,v.order,by unfold bandWidth; positivity,w.width_le v,
    w.cost_le v.bounded,hf.1,hf.2,?_,w.room,h.dim,?_,?_,?_,?_⟩
  · apply w.fits
    push_cast
    linarith only [v.bounded,v.large]
  · rw [power_swap]
    exact w.long hj
  · rw [power_swap]
    exact w.short hj'
  · intro u hu _
    exact soft_choice h.large hu w.scale hy
  · intro u hu hu'
    exact cut_budget hm ha v.order hu hu' h.const h.cap v.dimension v.ratio v.bounded
      v.large w.first w.scale w.base w.second h.d_one hp h.bound

lemma charge_bound {t : ℕ} (ht : t ≤ N) :
    let i := jump stride ^ t
    let S := (((100*n)^i:ℕ):ℝ)
    2*toll S (allowance S t) + 2*(log (2*(meanLimit r S+1))+7) ≤ charge (100*n) i t := by
  intro i S
  apply ((h.span ht).payment h.levels t).trans
  unfold charge i
  rw [Nat.cast_pow,log_pow,mul_assoc]

end Schedule
end LogRank.TangentArity.Cut
end

-- LogRank.TangentChoice.Main
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

theorem choice (C : ℝ) (L Lr : ℕ) (hC : 1 ≤ C) :
    Choice C L Lr (degree C + 1) 1200 (height (degree C) L Lr) := by
  intro I _ K D e n hK hD he he' hn hk hd hd'
  obtain ⟨p,N,h⟩ := schedule hK hD he he' hC hn hk hd hd'
  dsimp only
  rw [root_power hK]
  have v := h.levels
  have hh := large_nat h.large
  refine ⟨by omega,h.large,N,stride,v.final,h.size le_rfl,?_⟩
  intro t ht j hj hj' m hm hm'
  have hi := h.index ht.le
  refine ⟨h.size ht.le,count_index h.large v.dimension rfl hi hm',p,
    allowance _ t,?_,h.budget ht.le hj hj' hm hm',h.charge_bound ht.le⟩
  apply v.bounded.trans
  exact pow_le_pow_right₀ (by linarith only [v.dimension]) (by omega)

theorem choices : Choices :=
  fun C L Lr hC => ⟨degree C+1,height (degree C) L Lr,1200,
    Nat.succ_pos _,height_pos _ _ _,by decide,choice C L Lr hC⟩
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.First
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {K e : ℝ}

lemma scalar_rebase {V : Type} [Fintype V] {v : X → V → ℝ} (h : Scalar μ K e v) :
    Scalar μ (K^e) 1 v := by
  simpa only [Scalar,Tails,Real.rpow_one] using h

omit [DecidableEq I] in
lemma first_copy (h : Scalar μ K e (u.copies 1).v) : Scalar μ K e u.v := by
  let f : I → Fin 1 → I := fun i _ => i
  have hi : Function.Injective f := fun _ _ h => congrFun h 0
  have hv (x : X) : (push f)ᵀ *ᵥ (u.copies 1).v x = u.v x := by
    ext i
    rw [push_tr_apply]
    change ∏ _ : Fin 1, u.v x i = _
    simp
  intro B hb
  have ho := Op.push hi
  have ht := h _ ((ho.on_left (Op.of_small hb)).on_right ho.transpose).small
  have he (x : X) :
      quad (push f * B * (push f)ᵀ) ((u.copies 1).v x) = quad B (u.v x) := by
    rw [quad,← mulVec_mulVec,hv,← mulVec_mulVec,mv_dot,hv]
    rfl
  simpa only [he] using ht

lemma Size.scope {r : ℝ} (h : Size I r (K^e) S) (hc : Scalar μ K e u.v) :
    Scope u r (K^e) S :=
  ⟨h.dimension,h.large,h.scale,h.logdim,h.bound,h.control,cap hc⟩
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Right
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

def RightBound : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ},
    Budget I m n p A m₀ S k q C D Z L Lr →
    NoProduct u q p (m+1) m₀ A → u.ensemble.Isotropic 2 → Scalar μ k 1 u.v →
    ∀ G : Measurement Bool I, (∀ i, Op (G.F i) 1) →
    Usual μ q 11996 (fun x => ∀ l : Outcome (bandWidth D S), l ≠ 0 →
      Ready (component u m l x (G.F false)) S p) →
    ∃ P : Mat (Fin n → I × (Fin m → I)),
      (∀ x, 0 < μ x →
        Pᵀ *ᵥ ((u.prod (u.copies m)).copies n).v x = ((u.prod (u.copies m)).copies n).v x) ∧
      Moment P (u.independent (u.copies m))
        (insertMap 1 (pin u m D S) (extend (Fin m → I) G) score (penalty (log (S^p))))
        (n * toll S Z)

theorem recurrence_step (h : RightBound) (v : Budget I m n p A m₀ S k q C D Z L Lr)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hu : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (ha : Scalar μ k 1 (u.copies m).v) (hg : NoProduct u q p (m+1) m₀ A)
    (hh : Scope u D k S) {c : ℝ}
    (hw : 2*toll S Z + 2*(log (2*(meanLimit D S+1))+7) ≤ c) :
    Step (E u) n m c := by
  obtain ⟨G,hG,hd,hr⟩ := prepare v hop hm hreg hu hc ha
  obtain ⟨P,hP,hb⟩ := h v hg hu hc G hG hr
  exact hh.step v.count hu P 1 _ _ hP (by simp) hb hd
    (by linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)])
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFactor.Bands
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {X U V W Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {T : Matrix (V × W) U ℝ} {δ ω : ℝ} {μ : Law X}

structure Bands (μ : Law X) (z : X → Z → ℝ) (ω : ℝ) where
  I : Type
  [fin : Fintype I]
  A : Matrix Z I ℝ
  op : Op A 1
  size : ω * Fintype.card I ≤ 1
  low : Mat Z
  bound : Op low 1
  eq : low = 1-A*Aᵀ
  spread : Spread μ (fun x => low *ᵥ z x) ω

instance {μ : Law X} {z : X → Z → ℝ} {ω : ℝ} (obj : Bands μ z ω) : Fintype obj.I := obj.fin

def divide {z : X → Z → ℝ} (h : Bdd μ z 1) (hw : 0 ≤ ω) : Bands μ z ω := by
  let H := High.make (second_psd μ z) hw
  apply Classical.choice
  obtain ⟨I,hI,A,hA,hQ,hsize⟩ := H.budget
  refine ⟨⟨I,A,hA,hsize.trans (by simpa only [one_pow] using h.trace_second),
    1-H.Q,H.comp_op,by rw [hQ],?_⟩⟩
  have he (M : Mat Z) : second μ (fun x => M *ᵥ z x) = M * second μ z * Mᵀ := by
    simp only [second,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      projector,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  rw [spread_iff,he,transpose_sub,transpose_one,H.symm]
  exact H.upper

namespace Thin
variable (q : Thin T δ) {b : X → V → ℝ}
    (c : Bands μ (fun x => q.Aᵀ *ᵥ b x) ω)

def image (q : Thin T δ) (b : X → V → ℝ) (x : X) := q.Aᵀ *ᵥ b x

lemma image_bound (hb : Bdd μ b 1) : Bdd μ (q.image b) 1 :=
  fun _ hx => (vnorm_small q.op.transpose.small _).trans (hb _ hx)

def low (x : X) := c.low *ᵥ (q.image b x)

def weak (x : X) := q.A *ᵥ (q.low c x)

def strong (x : X) := c.Aᵀ *ᵥ (q.image b x)

def embed := q.A * c.A

lemma embed_op : Op (q.embed c) 1 := q.op.on_right c.op

lemma low_bound (hb : Bdd μ b 1) : Bdd μ (q.low c) 1 :=
  fun _ hx => (vnorm_small c.bound.small _).trans (q.image_bound hb _ hx)

lemma weak_bound (hb : Bdd μ b 1) : Bdd μ (q.weak c) 1 :=
  fun _ hx => (vnorm_small q.op.small _).trans (q.low_bound c hb _ hx)

lemma strong_bound (hb : Bdd μ b 1) : Bdd μ (q.strong c) 1 :=
  fun _ hx => (vnorm_small c.op.transpose.small _).trans (q.image_bound hb _ hx)

def score (a : X → U → ℝ) (x : X) :=
  vnorm (test T (a x) (q.embed c *ᵥ q.strong c x))

lemma score_le (ht : Small T) {a : X → U → ℝ} (ha : Bdd μ a 1) (hb : Bdd μ b 1)
    (x : X) (hx : 0 < μ x) : q.score c a x ≤ 1 :=
  test_bdd ht (ha x hx)
    ((vnorm_small (q.embed_op c).small _).trans (q.strong_bound c hb _ hx))

lemma residual (x : X) :
    b x - q.weak c x = b x - q.A *ᵥ (q.image b x) + q.embed c *ᵥ q.strong c x := by
  rw [weak,low,c.eq,sub_mulVec,one_mulVec,mulVec_sub,embed,strong,
    ← mulVec_mulVec,← mulVec_mulVec]
  abel

lemma lost_score {a : X → U → ℝ} (ha : Bdd μ a 1) (hb : Bdd μ b 1)
    (x : X) (hx : 0 < μ x) :
    vnorm (test T (a x) (b x - q.weak c x)) ≤ δ + q.score c a x := by
  rw [q.residual c,test,mulVec_add]
  exact (vnorm_add _ _).trans (add_le_add (q.lost (ha x hx) (hb x hx)) le_rfl)

end Thin
end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.LowProduct
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {j : ℕ} {W : Fin j → Type}
    [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}
    {δ ω C K D ε e : ℝ} {μ : Law X} {b : ∀ i, X → W i → ℝ} {L : ℕ}

lemma pi_card {I : Fin j → Type} [∀ i, Fintype (I i)] (hk : 0 ≤ K)
    (hc : ∀ i, (Fintype.card (I i):ℝ) ≤ K^D) :
    (Fintype.card (∀ i, I i):ℝ) ≤ K^(D*j) := by
  rw [Fintype.card_pi,Nat.cast_prod,rpow_mul_natCast hk]
  exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hc i)).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin])

lemma low_product (q : ∀ i, Thin (face F i) δ)
    (c : ∀ i, Bands μ ((q i).image (b i)) ω)
    (hm : Multi C L) (hk : 2 ≤ K) (hd : 1 ≤ D*j) (he : 0 < e) (he' : e ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hw : 0 ≤ ω)
    (hl : (2+D*j+(j:ℝ)+1/e+log (2/ε))^L ≤ log K)
    (hF : Small F) (hb : ∀ i, Bdd μ (b i) 1)
    (hc : ∀ i, (Fintype.card (q i).Z:ℝ) ≤ K^D)
    (hs : ∀ i, Scalar μ K e ((q i).image (b i))) :
    μ.E (fun x => vnorm (Fᵀ *ᵥ product (fun i => (q i).weak (c i) x))^2) ≤
      2*(multiplier C (D*j) e)^(2*j) * ω^j * Fintype.card U + 2*ε^2 := by
  let A := tensorMap (fun i => (q i).A)
  have hop : Op A 1 := by
    simpa only [prod_const_one] using (Op.product (a := fun _ => 1) (fun i => (q i).op))
  have hp := product_image (μ := μ) (u := fun x i => (q i).low (c i) x) (a := fun _ => ω)
    hm hk hd he he' hε hε' (by simpa only [Fintype.card_fin] using hl)
    (pi_card (by linarith : 0 ≤ K) hc)
    (fun x hx i => (q i).low_bound (c i) (hb i) x hx)
    (fun i => (c i).bound.scalar (hs i)) (fun _ => hw) (fun i => (c i).spread)
    ((Op.of_small hF).transpose.on_right hop)
  simpa only [A,← mulVec_mulVec,tensorMap_apply,Thin.weak,Fintype.card_fin,
    prod_const,card_univ,one_pow,mul_one] using hp

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Select
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {j : ℕ} {W : Fin j → Type}
    [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}
    {δ ω w d : ℝ} {μ : Law X} {b : ∀ i, X → W i → ℝ} {a : X → U → ℝ}

lemma choose_score (z : X → ℝ) (t : Fin j → X → ℝ)
    (hw : 0 ≤ w) (hsize : w/4 + j*δ + j*(d+d) < w)
    (hz : μ.E (fun x => (z x)^2) ≤ (w/4)^2)
    (ht : ∀ x, 0 < μ x → w ≤ z x + j*δ + ∑ i, t i x) :
    ∃ i, d+d ≤ μ.E (t i) := by
  have he := μ.le_E_of_forall_le ht
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_sum μ t] at he
  have hu := le_of_sq_le_sq ((E_square μ z).trans hz) (by positivity : 0 ≤ w/4)
  by_contra! h
  have hb := sum_le_sum (s := univ) (fun i _ => (h i).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  linarith only [he,hb,hu,hsize]

lemma choose_factor (q : ∀ i, Thin (face F i) δ)
    (c : ∀ i, Bands μ ((q i).image (b i)) ω)
    (hd : 0 < d) (hF : Small F) (ha : Bdd μ a 1) (hb : ∀ i, Bdd μ (b i) 1)
    (hw : 0 ≤ w) (hsize : w/4 + j*δ + j*(d+d) < w)
    (hz : μ.E (fun x => vnorm (Fᵀ *ᵥ product (fun i => (q i).weak (c i) x))^2) ≤ (w/4)^2)
    (ht : ∀ x, 0 < μ x → w ≤ |(F *ᵥ a x) ⬝ᵥ product (fun i => b i x)|) :
    ∃ i, ∃ ρ : Law X, Shift μ ρ (log (1/d)) ∧
      ∀ x, 0 < ρ x → d ≤ (q i).score (c i) a x := by
  have tri (a b : ℝ) : |a| ≤ |b| + |a-b| :=
    (show |a| = |b + (a-b)| by congr 1; ring).trans_le (abs_add_le _ _)
  let u := fun x i => (q i).weak (c i) x
  let z := fun x => vnorm (Fᵀ *ᵥ product (u x))
  let t := fun i => (q i).score (c i) a
  have h (x : X) (hx : 0 < μ x) : w ≤ z x + j*δ + ∑ i, t i x := by
    have hp := (telescope F (a x) (b := fun i => b i x) (c := u x)
      (fun i => hb i x hx) (fun i => (q i).weak_bound (c i) (hb i) x hx)).trans
      (sum_le_sum fun i _ => (q i).lost_score (c i) ha (hb i) x hx)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
    have hu : |(F *ᵥ a x) ⬝ᵥ product (u x)| ≤ z x := by
      rw [dotProduct_comm, mv_dot]
      exact (dot_bound _ _).trans (mul_le_of_le_one_right (vnorm_nn _) (ha x hx))
    rw [add_assoc]
    exact (ht x hx).trans ((tri _ _).trans (add_le_add hu hp))
  obtain ⟨i,hi⟩ := choose_score z t hw hsize hz h
  refine ⟨i,Shift.of_gap μ (t i) hd zero_lt_one hi (fun x hx => ?_)⟩
  exact ((q i).score_le (c i) (face_small hF i) ha (hb i) x hx).trans
    (le_add_of_nonneg_left hd.le)

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Extract
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
  {μ ν ρ : Law X} {T : Matrix (V × W) U ℝ} {δ r k d d' : ℝ}
  {a : X → U → ℝ} {b : X → V → ℝ}

def Pair (μ ρ : Law X) (a : X → U → ℝ) (r k d : ℝ) : Prop :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (M : Matrix U (V × W) ℝ),
    Small M ∧
    (Fintype.card V:ℝ) ≤ r ∧
    (Fintype.card W:ℝ) ≤ (Fintype.card U:ℝ) * r ∧
    (∀ z : V → ℝ, μ.E (fun x =>
      vnorm (fun w => ∑ v, z v * (Mᵀ *ᵥ a x) (v,w))^2) ≤ k * vnorm z^2) ∧
    ∃ (f : X → V → ℝ) (g : X → W → ℝ), Bdd ρ f 1 ∧ Bdd ρ g 1 ∧
      ∀ x, 0 < ρ x → d ≤ a x ⬝ᵥ (M *ᵥ prodVec (f x) (g x))

lemma extract (q : Thin T δ) (c : Bands ν (q.image b) r⁻¹)
    (h : Small T) (hr : 0 < r) (hk : 0 ≤ k) (hd : d' ≤ d)
    (hν : Shift ν ρ (log (1/d))) (hb : Bdd ν b 1)
    (hm : ∀ z : V → ℝ, μ.E (fun x => vnorm (test T (a x) z)^2) ≤ k * vnorm z^2)
    (ht : ∀ x, 0 < ρ x → d ≤ q.score c a x) : Pair μ ρ a r k d' := by
  let A := q.embed c
  let R := compress (project Aᵀ T)
  have hs : Small R := compress_small (Cut.project_op (q.embed_op c).transpose (Op.of_small h)).small
  have he (x : X) (z : c.I → ℝ) :
      vnorm (test R (a x) z)^2 = vnorm (test T (a x) (A *ᵥ z))^2 := by
    rw [compress_test,test_project]
  have hw := (inv_mul_le_iff₀ hr).mp c.size
  rw [mul_one] at hw
  refine ⟨c.I,c.I × U,inferInstance,inferInstance,Rᵀ,(Op.of_small hs).transpose.small,
    hw,?_,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
  · intro z
    simp only [transpose_transpose]
    have ht (x : X) :
        (fun w => ∑ v, z v * (R *ᵥ a x) (v,w)) = test R (a x) z :=
      funext fun _ => (test_apply _ _ _ _).symm
    simp only [ht,he]
    exact (hm (A *ᵥ z)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (q.embed_op c).small _) _) hk)
  · choose g hg hg' using fun x => achieve R (a x) (q.strong c x)
    refine ⟨q.strong c,g,(q.strong_bound c hb).shift hν,fun x _ => hg x,fun x hx => ?_⟩
    rw [hg']
    refine hd.trans ((ht x hx).trans ?_)
    exact le_of_sq_le_sq (ge_of_eq (he x _)) (vnorm_nn _)

end LogRank.TangentArity.Prune
end
