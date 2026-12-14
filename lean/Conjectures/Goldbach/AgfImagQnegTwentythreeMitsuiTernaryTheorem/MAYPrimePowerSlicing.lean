import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYSquarefreeBox

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardPadic

open Finset Polynomial

private theorem value_product_le {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℤ) (L : ℕ) (h0 : ∀ j ∈ S, f j ≠ 0)
    (hv : ∀ j ∈ S, padicValInt p (f j) ≤ L) :
    padicValInt p (∏ j ∈ S, f j) ≤ S.card * L := by
  induction S using Finset.induction_on with
  | empty => simp [padicValInt]
  | @insert a S ha ih =>
    have h0' : ∀ j ∈ S, f j ≠ 0 := fun j hj => h0 j (mem_insert_of_mem hj)
    have hv' : ∀ j ∈ S, padicValInt p (f j) ≤ L := fun j hj => hv j (mem_insert_of_mem hj)
    rw [prod_insert ha, padicValInt.mul (h0 a (mem_insert_self ..)) (prod_ne_zero_iff.mpr h0'),
      card_insert_of_notMem ha, Nat.add_mul, one_mul]
    have h := Nat.add_le_add (hv a (mem_insert_self ..)) (ih h0' hv')
    omega

private theorem val_sum_large {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℚ) (L : ℤ)
    (hv : ∀ j ∈ S, f j = 0 ∨ L < padicValRat p (f j)) :
    (∑ j ∈ S, f j) = 0 ∨ L < padicValRat p (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert a S ha ih =>
    rw [sum_insert ha]
    have H := ih (fun j hj => hv j (mem_insert_of_mem hj))
    rcases hv a (mem_insert_self ..) with hzero | hval
    · simpa only [hzero, zero_add] using H
    · rcases H with hz | hs
      · rw [hz, add_zero]; exact Or.inr hval
      · by_cases hh : f a + ∑ j ∈ S, f j = 0
        · exact Or.inl hh
        · exact Or.inr ((lt_min hval hs).trans_le (padicValRat.min_le_padicValRat_add hh))

theorem separated_roots_card {p : ℕ} [hp : Fact p.Prime] (f : ℤ[X]) (hf : f ≠ 0)
    {e s : ℕ} (hs : 0 < s) (he : padicValInt p f.leadingCoeff + f.natDegree*(s-1) < e)
    (S : Finset ℤ) (hv : ∀ x ∈ S, (p:ℤ)^e ∣ f.eval x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬(p:ℤ)^s ∣ x-y) : S.card ≤ f.natDegree := by
  classical
  by_contra! hlarge
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlarge)
  let den := fun i : ℤ => ∏ j ∈ T.erase i, (i-j)
  let v := fun i : ℤ => ((f.eval i : ℤ) : ℚ)/(den i : ℚ)
  have hn (i : ℤ) : den i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (mem_erase.mp hj).1.symm
  have V (i : ℤ) (hi : i ∈ T) : padicValInt p (den i) ≤ f.natDegree*(s-1) := by
    have hval (j : ℤ) (hj : j ∈ T.erase i) : padicValInt p (i-j) ≤ s-1 := by
      have hn := hd i (hTS hi) j (hTS (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      by_contra! hh
      exact hn ((padicValInt_dvd_iff s (i-j)).mpr (Or.inr (by omega)))
    have h := value_product_le (p:=p) (T.erase i) (fun j => i-j) (s-1)
      (fun _ hj => sub_ne_zero.mpr (mem_erase.mp hj).1.symm) hval
    simpa only [den, card_erase_of_mem hi, hT, Nat.succ_sub_one] using h
  have hval (i : ℤ) (hi : i ∈ T) : v i = 0 ∨ (padicValInt p f.leadingCoeff : ℤ) < padicValRat p (v i) := by
    by_cases hz : f.eval i = 0
    · exact Or.inl (by simp [v,hz])
    · right
      have htop := ((padicValInt_dvd_iff e (f.eval i)).mp (hv i (hTS hi))).resolve_left hz
      dsimp only [v]
      rw [padicValRat.div (p:=p) (by exact_mod_cast hz) (by exact_mod_cast hn i),
        padicValRat.of_int, padicValRat.of_int]
      have hmore := V i hi
      omega
  let P := f.map (Int.castRingHom ℚ)
  have hmap : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hmap).mpr hf
  have hdeg : P.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hmap f
  have hinj : Set.InjOn (fun i : ℤ => (i : ℚ)) T := Int.cast_injective.injOn
  have hdP : P.degree < (T.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hP, hdeg, hT]
    exact_mod_cast Nat.lt_succ_self _
  have hc := Lagrange.coeff_eq_sum hinj hdP
  have hid : (f.leadingCoeff : ℚ) = ∑ i ∈ T, v i := by
    calc
      _ = P.coeff (T.card-1) := by
        rw [hT, Nat.succ_sub_one]
        exact (Polynomial.coeff_map (Int.castRingHom ℚ) _).symm
      _ = _ := hc.trans (by
        apply sum_congr rfl
        intro i _
        have hh : P.eval (i : ℚ) = ((f.eval i : ℤ) : ℚ) :=
          Polynomial.eval_map_apply (p := f) (Int.castRingHom ℚ) i
        rw [hh]
        simp [v, den, Int.cast_prod, Int.cast_sub])
  have hc0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hsum := val_sum_large T v (padicValInt p f.leadingCoeff : ℤ) hval
  rw [←hid] at hsum
  rcases hsum with h | h
  · exact hc0 (by exact_mod_cast h)
  · rw [padicValRat.of_int] at h
    exact (lt_irrefl _ h)

theorem residue_image_bound {p : ℕ} [hp : Fact p.Prime] (f : ℤ[X]) (hf : f ≠ 0)
    {e s : ℕ} (hs : 0 < s) (he : padicValInt p f.leadingCoeff + f.natDegree*(s-1) < e)
    (S : Finset ℤ) (hv : ∀ x ∈ S, (p:ℤ)^e ∣ f.eval x) :
    (S.image (fun x : ℤ => (x : ZMod (p^s)))).card ≤ f.natDegree := by
  classical
  let R := S.image (fun x : ℤ => (x : ZMod (p^s)))
  have hw (r : R) : ∃ x ∈ S, (x : ZMod (p^s)) = r.val := Finset.mem_image.mp r.property
  let pick := fun r : R => (hw r).choose
  have hmem (r : R) : pick r ∈ S := (hw r).choose_spec.1
  have hres (r : R) : (pick r : ZMod (p^s)) = r.val := (hw r).choose_spec.2
  have hinj : Function.Injective pick := by
    intro r t h
    exact Subtype.ext ((hres r).symm.trans ((congrArg (fun z : ℤ => (z : ZMod (p^s))) h).trans (hres t)))
  let T := Finset.univ.image pick
  have hcard : T.card = R.card := by
    simp only [T, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hsub : T ⊆ S := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact hmem r
  change R.card ≤ f.natDegree
  rw [← hcard]
  apply separated_roots_card f hf hs he T (fun x hx => hv x (hsub hx))
  intro x hx y hy hxy hdiv
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
  have hsame : (pick t : ZMod (p^s)) = (pick r : ZMod (p^s)) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    simpa only [Nat.cast_pow] using hdiv
  have hrt : t = r := Subtype.ext ((hres t).symm.trans (hsame.trans (hres r)))
  exact hxy (congrArg pick hrt.symm)

end MaynardPadic

namespace MaynardFullDetPencil
open Polynomial Finset
open scoped Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

noncomputable def pencil (U V : Matrix ι ι R) : R[X] :=
  (Matrix.of fun i j => C (U i j) * X + C (V i j)).det

private theorem expansion (U V : Matrix ι ι R) :
    pencil U V = ∑ σ : Equiv.Perm ι, C (((σ.sign : ℤ) : R)) *
      ∏ i : ι, (C (U (σ i) i) * X + C (V (σ i) i)) := by
  classical
  rw [pencil, Matrix.det_apply]
  exact sum_congr rfl fun σ _ => by simp only [Units.smul_def,zsmul_eq_mul,map_intCast,Matrix.of_apply]

private theorem linear_degree (a b : R) : (C a * X + C b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))

theorem pencil_natDegree_le (U V : Matrix ι ι R) : (pencil U V).natDegree ≤ Fintype.card ι := by
  classical
  rw [expansion]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_prod_le _ _).trans ((sum_le_sum (fun i _ => linear_degree (U (σ i) i) (V (σ i) i))).trans_eq ?_)
  simp

theorem pencil_coeff_card (U V : Matrix ι ι R) : (pencil U V).coeff (Fintype.card ι) = U.det := by
  classical
  rw [expansion,finsetSum_coeff,Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  rw [coeff_C_mul, Units.smul_def, zsmul_eq_mul]
  apply congrArg _
  have h := Polynomial.coeff_prod_of_natDegree_le (univ : Finset ι)
    (fun i => C (U (σ i) i) * X + C (V (σ i) i)) 1 (fun i _ => linear_degree _ _)
  simpa [coeff_add, coeff_C_mul] using h

theorem pencil_natDegree (U V : Matrix ι ι R) (h : U.det ≠ 0) :
    (pencil U V).natDegree = Fintype.card ι :=
  natDegree_eq_of_le_of_coeff_ne_zero (pencil_natDegree_le U V) (by rwa [pencil_coeff_card])

theorem pencil_leadingCoeff (U V : Matrix ι ι R) (h : U.det ≠ 0) :
    (pencil U V).leadingCoeff = U.det := by
  rw [← coeff_natDegree, pencil_natDegree U V h, pencil_coeff_card]

theorem pencil_eval (U V : Matrix ι ι R) (t : R) : (pencil U V).eval t = (t • U + V).det := by
  classical
  change (evalRingHom t) (Matrix.of fun i j => C (U i j) * X + C (V i j)).det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change (C (U i j) * X + C (V i j)).eval t = t * U i j + V i j
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C,mul_comm]

theorem along_linear_map {M : Type*} [AddCommMonoid M] [Module R M]
    (L : M →ₗ[R] Matrix ι ι R) (x w : M) (h : (L w).det ≠ 0) :
    let P := pencil (L w) (L x)
    P.natDegree = Fintype.card ι ∧ P.leadingCoeff = (L w).det ∧
      ∀ t : R, P.eval t = (L (x + t • w)).det := by
  refine ⟨pencil_natDegree _ _ h,pencil_leadingCoeff _ _ h,fun t => ?_⟩
  rw [pencil_eval, map_add, map_smul, add_comm]

end MaynardFullDetPencil

namespace MaynardPrimeSlicing

open Finset Polynomial MaynardPadic MaynardLocal
open scoped Classical

theorem count_via_lines {G T : Type*} [AddGroup G] [Fintype G] [Fintype T]
    (B : Finset G) (v : T → G) (H : ℕ)
    (hH : ∀ x : G, (univ.filter (fun t : T => x+v t ∈ B)).card ≤ H) :
    Fintype.card T * B.card ≤ Fintype.card G * H := by
  classical
  let F := fun (x : G) (t : T) => if x+v t ∈ B then (1:ℕ) else 0
  have hswap (t : T) : ∑ x : G, F x t = B.card := by
    calc
      _ = ∑ x : G, (if x ∈ B then (1:ℕ) else 0) :=
        Equiv.sum_comp (Equiv.addRight (v t)) (fun x : G => if x ∈ B then (1:ℕ) else 0)
      _ = _ := by simp
  calc
    _ = ∑ t : T, ∑ x : G, F x t := by simp [hswap]
    _ = ∑ x : G, ∑ t : T, F x t := sum_comm
    _ ≤ ∑ _x : G, H := by
      apply sum_le_sum
      intro x _
      simpa only [F, sum_boole, Nat.cast_id] using hH x
    _ = _ := by simp

theorem complete_interval_roots {p e s : ℕ} [hp : Fact p.Prime] (hs : 0 < s) (hse : s ≤ e)
    (f : ℤ[X]) (hf : f ≠ 0) (he : padicValInt p f.leadingCoeff + f.natDegree*(s-1) < e) :
    ((univ : Finset (Fin (p^e))).filter (fun t => (p:ℤ)^e ∣ f.eval (t.val : ℤ))).card ≤
       f.natDegree * p^(e-s) := by
  classical
  let T := (univ : Finset (Fin (p^e))).filter (fun t => (p:ℤ)^e ∣ f.eval (t.val:ℤ))
  let S := T.image (fun t : Fin (p^e) => (t.val:ℤ))
  let R := S.image (fun x : ℤ => (x : ZMod (p^s)))
  have hr : R.card ≤ f.natDegree := by
    apply residue_image_bound f hf hs he S
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ht).2
  have hsub : T ⊆ univ.filter (fun t : Fin (p^e) => (t.val : ZMod (p^s)) ∈ R) := by
    intro t ht
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := mem_image_of_mem (fun x : ℤ => (x : ZMod (p^s))) (mem_image_of_mem (fun u : Fin (p^e) => (u.val:ℤ)) ht)
    simpa only [Int.cast_natCast] using h
  have hsplit : p^e = p^(e-s)*p^s := by rw [← pow_add, Nat.sub_add_cancel hse]
  have hdpos : 0 < p^s := pow_pos hp.out.pos _
  have hcard (r : ZMod (p^s)) : residueFiber (p^e) r = p^(e-s) := by
    rw [residue_fiber_exact hdpos, hsplit, Nat.mul_mod_left, Nat.mul_div_cancel _ hdpos]
    simp
  calc
    _ ≤ _ := card_le_card hsub
    _ = ∑ r ∈ R, residueFiber (p^e) r := (sum_card_fiberwise_eq_card_filter ..).symm
    _ = R.card * p^(e-s) := by simp [hcard]
    _ ≤ _ := Nat.mul_le_mul_right _ hr

theorem prime_power_line_density {G : Type*} [AddGroup G] [Fintype G] {p e d : ℕ}
    [hp : Fact p.Prime] (he : 0 < e) (hd : 0 < d) (B : Finset G) (v : Fin (p^e) → G)
    (h : ∀ x : G, ∃ f : ℤ[X], f.natDegree=d ∧ ¬(p:ℤ) ∣ f.leadingCoeff ∧
      ∀ t : Fin (p^e), x+v t ∈ B → (p:ℤ)^e ∣ f.eval (t.val:ℤ)) :
    p^e * B.card ≤ Fintype.card G * (d * p^(e-(e ⌈/⌉ d))) := by
  classical
  let s := e ⌈/⌉ d
  have hsmall : s ≤ e := (ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left _ hd)
  have hlarge : e ≤ d*s := (ceilDiv_le_iff_le_mul hd).mp (le_refl s)
  have hs : 0 < s := by
    by_contra! hzero
    have hz : s = 0 := by omega
    rw [hz,Nat.mul_zero] at hlarge
    omega
  have hex : d*(s-1) < e := by
    by_contra! hh
    have hbad : s ≤ s-1 := (ceilDiv_le_iff_le_mul hd).mpr hh
    omega
  rw [← Fintype.card_fin (p^e)]
  apply count_via_lines B v
  intro x
  obtain ⟨f,hf,hc,hv⟩ := h x
  have hf0 : f≠0 := by intro h; simp [h] at hf; omega
  have hval : padicValInt p f.leadingCoeff = 0 := by
    by_contra! hh
    apply hc
    have hpow := (padicValInt_dvd_iff (p:=p) 1 f.leadingCoeff).mpr (Or.inr (by omega : 1≤padicValInt p f.leadingCoeff))
    simpa using hpow
  have hsub : (univ.filter (fun t : Fin (p^e) => x+v t ∈ B)) ⊆
      univ.filter (fun t : Fin (p^e) => (p:ℤ)^e ∣ f.eval (t.val:ℤ)) := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,hv t (mem_filter.mp ht).2⟩
  exact (card_le_card hsub).trans
    ((complete_interval_roots hs hsmall f hf0 (by rw [hval,hf,zero_add]; exact hex)).trans_eq (by rw [hf]))

theorem determinant_line_density {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {p e : ℕ} [hp : Fact p.Prime] (he : 0<e) (hd : 0 < Fintype.card κ)
    (L : (ι → ℤ) →ₗ[ℤ] Matrix κ κ ℤ) (w : ι → ℤ) (hw : ¬(p:ℤ) ∣ (L w).det)
    (B : Finset (ι → ZMod (p^e)))
    (hB : ∀ z : ι → ℤ, (fun i => (z i : ZMod (p^e))) ∈ B → (p:ℤ)^e ∣ (L z).det) :
    p^e * B.card ≤ (p^e)^(Fintype.card ι) *
      (Fintype.card κ * p^(e-(e ⌈/⌉ Fintype.card κ))) := by
  classical
  have hpos := pow_pos hp.out.pos e
  let : NeZero (p^e) := ⟨hpos.ne'⟩
  let v := fun (t : Fin (p^e)) (i : ι) => (t.val : ZMod (p^e))*(w i : ZMod (p^e))
  have hw0 : (L w).det ≠ 0 := fun h => hw (h ▸ dvd_zero _)
  have h := prime_power_line_density he hd B v (fun x => by
    let z := fun i : ι => ((x i).val : ℤ)
    obtain ⟨hdeg,hlc,hev⟩ := MaynardFullDetPencil.along_linear_map L z w hw0
    refine ⟨_,hdeg,hlc ▸ hw,fun t ht => ?_⟩
    rw [hev]
    apply hB
    have hmap : (fun i => ((z + (t.val:ℤ) • w) i : ZMod (p^e))) = x+v t := by
      funext i
      simp [z,v,Pi.add_apply]
    rwa [hmap])
  simpa only [Fintype.card_fun,ZMod.card] using h

end MaynardPrimeSlicing
