import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Tuple

/-!
On the unrestricted product domain, fixing one coordinate to 1 and
reinserting its actual value gives a convenient decomposition of sums.
-/

noncomputable section
namespace FixedCluster.Gain
open Finset Function

variable {K W R : ℕ} {g : ℕ → ℝ} {d : Fin K → ℕ} {j : Fin K}

def full (W R K : ℕ) := Fintype.piFinset fun _ : Fin K => gDomain W R

def slot (W R : ℕ) (j : Fin K) := (full W R K).filter fun d => d j = 1

def density (g : ℕ → ℝ) (d : Fin K → ℕ) :=
  ∏ i, (g (d i))^2 / ((d i).totient : ℝ)

theorem density_nonneg (g : ℕ → ℝ) (d : Fin K → ℕ) : 0 ≤ density g d :=
  prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem insert_mem (hd : d ∈ full W R K) {a : ℕ} (ha : a ∈ gDomain W R) (j : Fin K) :
    update d j a ∈ full W R K := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i = j
  · simpa only [hi,update_self] using ha
  · rw [update_of_ne hi]
    exact Fintype.mem_piFinset.mp hd i

theorem sum_slot (hR : 1 ≤ R) (W : ℕ) (j : Fin K) (F : (Fin K → ℕ) → ℝ) :
    ∑ d ∈ full W R K, F d =
    ∑ d ∈ slot W R j, ∑ a ∈ gDomain W R, F (update d j a) := by
  have h1 : 1 ∈ gDomain W R := by simp [gDomain,hR]
  rw [← sum_product']
  refine sum_bij' (fun d _ => (update d j 1,d j)) (fun u _ => update u.1 j u.2)
    ?_ ?_ ?_ ?_ ?_
  · exact fun d hd => mem_product.mpr ⟨mem_filter.mpr
      ⟨insert_mem hd h1 j,update_self _ _ _⟩, Fintype.mem_piFinset.mp hd j⟩
  · intro u hu
    obtain ⟨hd,ha⟩ := mem_product.mp hu
    exact insert_mem (mem_filter.mp hd).1 ha j
  · intro d _
    rw [update_idem,update_eq_self]
  · rintro ⟨d,a⟩ h
    have he : d j = 1 := (mem_filter.mp (mem_product.mp h).1).2
    change (update (update d j a) j 1, update d j a j) = (d,a)
    rw [update_idem,update_self,← he,update_eq_self]
  · intro d _
    rw [update_idem,update_eq_self]

theorem insert_prod {α : Type} [CommMonoid α] (f : ℕ → α) (hf : f 1 = 1)
    (hd : d j = 1) (a : ℕ) :
    (∏ i, f (update d j a i)) = (∏ i, f (d i)) * f a := by
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ (fun i => f (d i)) (mem_univ j)]
  rw [update_self,hd,hf,mul_one]
  refine congrArg (· * f a) (prod_congr rfl fun i hi => ?_)
  rw [update_of_ne (mem_erase.mp hi).1]

theorem tprod_insert (hd : d j = 1) (a : ℕ) :
    tprod (update d j a) = tprod d * a :=
  insert_prod id rfl hd a

theorem density_insert (hg : g 1 = 1) (hd : d j = 1) (a : ℕ) :
    density g (update d j a) = density g d * ((g a)^2 / (a.totient:ℝ)) :=
  insert_prod (fun n => (g n)^2 / (n.totient:ℝ)) (by simp [hg]) hd a

theorem mass_full (W R K : ℕ) (g : ℕ → ℝ) :
    ∑ d ∈ full W R K, density g d = (tau W R g)^K := by
  have h := sum_prod_piFinset (gDomain W R)
    (fun (_ : Fin K) (a : ℕ) => (g a)^2/(a.totient:ℝ))
  simpa only [full,density,tau,prod_const, card_univ,Fintype.card_fin] using h

theorem mass_slot (hR : 1 ≤ R) (W : ℕ) (j : Fin K) (hg : g 1 = 1) :
    (∑ d ∈ slot W R j, density g d) * tau W R g = (tau W R g)^K := by
  rw [← mass_full, sum_slot hR W j, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [tau,mul_sum]
  exact sum_congr rfl fun a _ => (density_insert hg (mem_filter.mp hd).2 a).symm

theorem totient_prod (s : Finset (Fin K)) (d : Fin K → ℕ)
    (hs : Squarefree (∏ i ∈ s, d i)) :
    (∏ i ∈ s, d i).totient = ∏ i ∈ s, (d i).totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi] at hs
    obtain ⟨hc,_,hs'⟩ := Nat.squarefree_mul_iff.mp hs
    rw [prod_insert hi,prod_insert hi,Nat.totient_mul hc, ih hs']

theorem density_sq (g : ℕ → ℝ) (hs : Squarefree (tprod d)) :
    density g d = (y g d)^2 / ((tprod d).totient : ℝ) := by
  rw [density,prod_div_distrib,y,← prod_pow,tprod,totient_prod _ _ hs,Nat.cast_prod]

theorem sf_total (hs : ∀ i, Squarefree (d i))
    (hc : ∀ i, (d i).Coprime (tprod (update d i 1))) :
    Squarefree (tprod d) := by
  suffices ∀ s : Finset (Fin K), Squarefree (∏ i ∈ s, d i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.of_dvd_right ?_ (hc i),hs i,ih⟩
    rw [tprod,prod_update_of_mem (mem_univ i),one_mul]
    refine prod_dvd_prod_of_subset _ _ _ ?_
    exact fun j hj => mem_sdiff.mpr ⟨mem_univ j, fun e => hi ((mem_singleton.mp e) ▸ hj)⟩

end FixedCluster.Gain
