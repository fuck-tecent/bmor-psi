import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MeshPNT

namespace RadicalSieve.Mesh
open Finset Filter NumberField CMGold MaynardComparison MaynardIdealAnalytic
open scoped Classical Topology
noncomputable section
variable {m : ℕ}

variable {K : Type} [Field K] [NumberField K] {n H : ℕ} {a c : ℝ}

def tupleHead (x : Fin (m+1) → Ideal (𝓞 K)) (i : Fin m) := x i.castSucc

def massProd (v : Fin m → Ideal (𝓞 K)) := ∏ i, ((v i).absNorm:ℝ)

theorem head_mul (P : Fin (m+1) → Ideal (𝓞 K)) :
    (∏ i, tupleHead P i) * P (Fin.last m) = ∏ i, P i := (Fin.prod_univ_castSucc P).symm

theorem head_norm (v : Fin m → Ideal (𝓞 K)) :
    ((Ideal.absNorm (∏ i, v i)):ℝ) = massProd v := by
  rw [massProd,map_prod,Nat.cast_prod]

def smallLimit (K : Type) [Field K] [NumberField K] (n H u : ℕ) :=
  ∀ S : Finset (Ideal (𝓞 K)),
    (∀ P ∈ S, P.absNorm.Prime ∧ height u ≤ ht n H P ∧ ht n H P ≤ height (u+1)) →
    ∑ P ∈ S, 1/(P.absNorm:ℝ) ≤ (10001/10000)/(u:ℝ)

def largeLimit (K : Type) [Field K] [NumberField K] (n H u : ℕ) (a c : ℝ) :=
  ∀ (d : ℝ), 0<d → ∀ S : Finset (Ideal (𝓞 K)),
    (∀ P ∈ S, P.absNorm.Prime ∧ 999/1000*height u ≤ ht n H P ∧
      a*(H:ℝ)^n < d*(P.absNorm:ℝ) ∧ d*(P.absNorm:ℝ) ≤ c*(H:ℝ)^n) →
    (S.card:ℝ) ≤ (2203/100)*baseline n H a c * ((resolution:ℝ)/u) * (1/d)

def fitsPrime (n H : ℕ) (x : Fin (m+1) → ℕ) (I : Ideal (𝓞 K))
    (P : Fin (m+1) → Ideal (𝓞 K)) :=
  (∏ i, P i) = I ∧ (∀ i, (P i).absNorm.Prime) ∧
  Fit x (Fin.last m) (fun i => ht n H (P i))

variable {x : Fin (m+1) → ℕ}
variable {S : Finset (Ideal (𝓞 K))}
variable {P : Ideal (𝓞 K) → Fin (m+1) → Ideal (𝓞 K)}

theorem last_card (ha : 0<a) (hc : a<c) (hB : 0<baseline n H a c)
    (hL : largeLimit K n H (x (Fin.last m)) a c)
    (hs : S ⊆ window K n a c H) (hp : ∀ I ∈ S, fitsPrime n H x I (P I))
    (v : Fin m → Ideal (𝓞 K)) (hv : ∀ I ∈ S, tupleHead (P I) = v) :
    (S.card:ℝ) ≤ (2203/100)*baseline n H a c * ((resolution:ℝ)/x (Fin.last m)) *
      (1/massProd v) := by
  rcases S.eq_empty_or_nonempty with e|e
  · have h : 0 ≤ massProd v := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [e,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨J,hJ⟩ := e
  have hd : 0 < massProd v := by
    rw [←hv J hJ]
    exact prod_pos fun i _ => Nat.cast_pos.mpr ((hp J hJ).2.1 i.castSucc).pos
  let g := fun I => P I (Fin.last m)
  have he (I) (hi : I ∈ S) : (∏ i, v i)*g I=I := by
    rw [← hv I hi]
    exact (head_mul (P I)).trans (hp I hi).1
  have hinj : Set.InjOn g S := by
    intro I hi J hj h
    exact (he I hi).symm.trans ((congrArg ((∏ i, v i) * ·) h).trans (he J hj))
  rw [← card_image_of_injOn hinj]
  apply hL _ hd
  intro Q hQ
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hQ
  refine ⟨(hp I hi).2.1 _, (hp I hi).2.2.last,?_⟩
  have hw := (mem_window K n ha.le (ha.trans hc).le H I).mp (hs hi)
  rw [← he I hi, map_mul,Nat.cast_mul,head_norm] at hw
  exact hw

theorem prime_product_sum (hs : S ⊆ window K n a c H)
    (hp : ∀ I ∈ S, fitsPrime n H x I (P I))
    (ha : 0<a) (hc : a<c) (hB : 0<baseline n H a c)
    (hL : largeLimit K n H (x (Fin.last m)) a c)
    (hU : ∀ j : Fin m, smallLimit K n H (x j.castSucc)) :
    (S.card:ℝ) ≤ (2203/100)*baseline n H a c * ((resolution:ℝ)/x (Fin.last m)) *
      ∏ j : Fin m, ((10001:ℝ)/10000)/(x j.castSucc:ℝ) := by
  let g := fun I => tupleHead (P I)
  let T := fun i : Fin m => S.image (fun I => g I i)
  let C := (2203/100)*baseline n H a c * ((resolution:ℝ)/x (Fin.last m))
  have hT (I) (hi : I ∈ S) : g I ∈ Fintype.piFinset T :=
    Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun J => g J i) hi
  have hs' := card_eq_sum_card_fiberwise hT
  rw [hs',Nat.cast_sum]
  have hle (j : Fin m) :
      ∑ Q ∈ T j, 1/(Q.absNorm:ℝ) ≤ (10001/10000)/(x j.castSucc:ℝ) := by
    apply hU j
    intro Q hQ
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hQ
    obtain ⟨hl,hr⟩ := (hp I hI).2.2.cell j.castSucc (Fin.castSucc_ne_last j)
    exact ⟨(hp I hI).2.1 j.castSucc,hl,hr.le⟩
  have hsum : (∑ v ∈ Fintype.piFinset T, 1/massProd v) =
      ∏ j : Fin m, ∑ Q ∈ T j, 1/(Q.absNorm:ℝ) := by
    rw [prod_univ_sum]
    exact sum_congr rfl fun _ _ => by rw [massProd,prod_div_distrib,prod_const_one]
  calc
    _ ≤ C * ∑ v ∈ Fintype.piFinset T, 1/massProd v := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      exact last_card ha hc hB hL ((filter_subset ..).trans hs)
        (fun I hi => hp I (mem_filter.mp hi).1) v (fun I hi => (mem_filter.mp hi).2)
    _ ≤ _ := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun j _ => sum_nonneg (fun _ _ => by positivity)) (fun j _ => hle j)) (by unfold C; positivity)

theorem pack_constant (hm : m+1≤22) (x : Fin (m+1) → ℕ) {A : ℝ} (hA : 0<A) :
    (2203/100)*A * ((resolution:ℝ)/x (Fin.last m)) *
      (∏ j : Fin m, ((10001:ℝ)/10000)/(x j.castSucc:ℝ)) ≤
      221/10 * A * ((resolution:ℝ) / ((∏ i, x i:ℕ):ℝ)) := by
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,Nat.cast_prod,
    Fin.prod_univ_castSucc]
  have h : (2203/100:ℝ) * (10001/10000)^m ≤ 221/10 := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10001/10000) (by omega : m≤21))
      (by norm_num : (0:ℝ)≤2203/100)).trans
    norm_num
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hA.le) (by positivity))
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end RadicalSieve.Mesh
