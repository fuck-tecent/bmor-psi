import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SquarefreeBox
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PolynomialSmallWindow

namespace MaynardMinorCRT

open Finset MaynardLocal
open scoped Classical

variable {σ ι : Type*} [Fintype σ] (f : ι → MvPolynomial σ ℤ)

noncomputable def zeroes (q : ℕ) [NeZero q] : Finset (σ → ZMod q) :=
  univ.filter fun x => ∀ i, MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x (f i) = 0

theorem mem_zeroes (q : ℕ) [NeZero q] (x : σ → ZMod q) :
    x ∈ zeroes f q ↔ ∀ i, MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x (f i) = 0 := by
  simp only [zeroes, mem_filter, mem_univ, true_and]

theorem mem_zeroes_int (q : ℕ) [NeZero q] (z : σ → ℤ) :
    (fun i => (z i : ZMod q)) ∈ zeroes f q ↔ ∀ i, (q:ℤ) ∣ MvPolynomial.eval z (f i) := by
  rw [mem_zeroes]
  apply forall_congr'
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (congrArg (· = 0) (MvPolynomial.eval₂_comp (Int.castRingHom (ZMod q)) z (f i)).symm).to_iff

noncomputable def density (q : ℕ) : ℝ :=
  if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    ((zeroes f q).card : ℝ) / (q:ℝ)^Fintype.card σ
  else 0

theorem density_eq (q : ℕ) [NeZero q] :
    density f q = ((zeroes f q).card:ℝ)/(q:ℝ)^Fintype.card σ := by
  rw [density, dite_eq_left (NeZero.ne q)]

theorem density_zero : density f 0 = 0 := by simp [density]

theorem density_nonneg (q : ℕ) : 0 ≤ density f q := by
  by_cases h : q = 0
  · simp [h,density_zero]
  let _ : NeZero q := ⟨h⟩
  rw [density_eq]
  positivity

theorem density_one : density f 1 = 1 := by
  have hf : zeroes f 1 = (univ : Finset (σ → ZMod 1)) := by
    ext x
    rw [mem_zeroes, iff_true_intro (mem_univ _)]
    exact iff_true_intro fun _ => Subsingleton.elim _ _
  rw [density_eq, hf, card_univ, Fintype.card_fun, ZMod.card]
  simp

theorem zeroes_card_mul {r s : ℕ} [NeZero r] [NeZero s] (hrs : r.Coprime s) :
    (zeroes f (r*s)).card = (zeroes f r).card * (zeroes f s).card := by
  classical
  let e := ZMod.chineseRemainder hrs
  let E : (σ → ZMod (r*s)) ≃ ((σ → ZMod r) × (σ → ZMod s)) :=
    (Equiv.piCongrRight (fun _ : σ => e.toEquiv)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  let φ := (RingHom.fst (ZMod r) (ZMod s)).comp e.toRingHom
  let ψ := (RingHom.snd (ZMod r) (ZMod s)).comp e.toRingHom
  rw [← card_product]
  apply card_equiv E
  intro x
  let z : σ → ℤ := fun i => ((x i).val : ℤ)
  have hz : (fun i => (z i : ZMod (r*s))) = x := by
    funext i
    simp only [z,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hx : (E x).1 = (fun i => (z i : ZMod r)) := by
    funext i
    change φ (x i) = _
    exact ((congrArg φ (congrFun hz i)).symm).trans (map_intCast φ _)
  have hy : (E x).2 = (fun i => (z i : ZMod s)) := by
    funext i
    change ψ (x i) = _
    exact ((congrArg ψ (congrFun hz i)).symm).trans (map_intCast ψ _)
  rw [mem_product, hx, hy, ←hz, mem_zeroes_int, mem_zeroes_int, mem_zeroes_int, ←forall_and]
  apply forall_congr'
  intro i
  rw [Nat.cast_mul]
  have hc : IsCoprime (r : ℤ) (s : ℤ) := hrs.isCoprime
  exact ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
    fun h => hc.mul_dvd h.1 h.2⟩

theorem density_mul {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) :
    density f (r*s) = density f r * density f s := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  rw [density_eq, density_eq, density_eq, zeroes_card_mul f hrs, Nat.cast_mul, Nat.cast_mul,
    mul_pow, div_mul_div_comm]

theorem density_prod {D : ℕ} (hD : 0 < D) :
    density f D = ∏ p ∈ D.primeFactors, density f (p^(D.factorization p)) := by
  classical
  have hp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
      density f (∏ p ∈ S, p^(D.factorization p)) = ∏ p ∈ S, density f (p^(D.factorization p)) := by
    induction S using Finset.induction with
    | empty => simp [density_one]
    | @insert p S h ih =>
      have hpp := hS p (mem_insert_self ..)
      have htail : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hc : (p^(D.factorization p)).Coprime (∏ q ∈ S, q^(D.factorization q)) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact ((Nat.coprime_primes hpp (htail q hq)).mpr (fun he => h (he ▸ hq))).pow _ _
      rw [prod_insert h, prod_insert h, density_mul f (pow_pos hpp.pos _)
        (prod_pos fun q hq => pow_pos (htail q hq).pos _) hc, ih htail]
  exact (congrArg (density f) (Nat.prod_primeFactors_pow_factorization hD.ne')).trans
    (hp D.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1))

private theorem finEquiv_val {q : ℕ} [NeZero q] (x : Fin q) :
    ZMod.finEquiv q x = (x.val : ZMod q) := by
  cases q with
  | zero => exact Fin.elim0 x
  | succ q =>
    apply ZMod.val_injective (q+1)
    change x.val = (x.val : ZMod (q+1)).val
    exact (ZMod.val_natCast_of_lt x.isLt).symm

theorem fiber_card {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (v : σ → ZMod d) :
    ((univ : Finset (σ → Fin q)).filter (fun x => (fun i => ((x i).val : ZMod d)) = v)).card =
      (q/d)^Fintype.card σ := by
  classical
  let A (i : σ) := (univ : Finset (Fin q)).filter fun x => (x.val : ZMod d) = v i
  have he : ((univ : Finset (σ → Fin q)).filter (fun x => (fun i => ((x i).val : ZMod d)) = v)) =
      Fintype.piFinset A := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A, funext_iff]
  have hc (i : σ) : (A i).card = q/d := by
    change residueFiber q (v i) = _
    rw [residue_fiber_exact hd, Nat.mod_eq_zero_of_dvd hdq]
    simp
  rw [he, Fintype.card_piFinset]
  simp only [hc, prod_const, card_univ]

theorem zeroes_card_le_of_dvd {q d : ℕ} [NeZero q] [NeZero d] (hdq : d ∣ q) :
    (zeroes f q).card ≤ (zeroes f d).card * (q/d)^Fintype.card σ := by
  classical
  let E : (σ → Fin q) ≃ (σ → ZMod q) := Equiv.piCongrRight fun _ => (ZMod.finEquiv q).toEquiv
  let A := univ.filter fun x => E x ∈ zeroes f q
  have hc : A.card = (zeroes f q).card := card_equiv E (fun _ => by simp only [A,mem_filter,mem_univ,true_and])
  let r := fun (x : σ → Fin q) (i : σ) => ((x i).val : ZMod d)
  have hsub : A ⊆ univ.filter (fun x => r x ∈ zeroes f d) := by
    intro x hx
    let z : σ → ℤ := fun i => ((x i).val : ℤ)
    have he : E x = fun i => (z i : ZMod q) := by
      funext i
      change ZMod.finEquiv q (x i) = _
      rw [finEquiv_val, show z i = ((x i).val : ℤ) from rfl,Int.cast_natCast]
    have hr : r x = fun i => (z i : ZMod d) := by funext i; simp [r,z]
    have hmem := (mem_filter.mp hx).2
    rw [he,mem_zeroes_int] at hmem
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hr,mem_zeroes_int]
    exact fun i => dvd_trans (by exact_mod_cast hdq) (hmem i)
  rw [←hc]
  calc
    _ ≤ _ := card_le_card hsub
    _ = ∑ v ∈ zeroes f d, (univ.filter fun x => r x = v).card := (sum_card_fiberwise_eq_card_filter ..).symm
    _ = _ := by
      have hh (v : σ → ZMod d) : (univ.filter fun x => r x = v).card = (q/d)^Fintype.card σ :=
        fiber_card (NeZero.pos d) hdq v
      simp [hh]

theorem density_le_of_dvd {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) : density f q ≤ density f d := by
  have hd := Nat.pos_of_dvd_of_pos hdq hq
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [density_eq, density_eq, div_le_div_iff₀ (pow_pos hq' _) (pow_pos hd' _)]
  have hc := zeroes_card_le_of_dvd f hdq
  have hh : (zeroes f q).card * d^Fintype.card σ ≤ (zeroes f d).card * q^Fintype.card σ := by
    apply (Nat.mul_le_mul_right (d^Fintype.card σ) hc).trans
    rw [Nat.mul_assoc, ←mul_pow, Nat.div_mul_cancel hdq]
  exact_mod_cast hh

theorem density_prime_pow_le {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    density f (p^e) ≤ density f p :=
  density_le_of_dvd f (pow_pos hp.pos _) (dvd_pow_self _ he.ne')

end MaynardMinorCRT

namespace MaynardMinorBox

open Finset MaynardResidueCover MaynardMinorCRT
open scoped Classical

variable {σ : Type*} [Fintype σ]

noncomputable def rect (b : σ → ℤ) (Y : σ → ℕ) : Finset (σ → ℤ) :=
  Fintype.piFinset fun i => Ico (b i) (b i + Y i)

theorem mem_rect {b : σ → ℤ} {Y : σ → ℕ} {x : σ → ℤ} :
    x ∈ rect b Y ↔ ∀ i, b i ≤ x i ∧ x i < b i + Y i := by
  simp only [rect, Fintype.mem_piFinset, mem_Ico]

private theorem interval_count {D : ℕ} (hD : 0 < D) (b : ℤ) (Y : ℕ) (r : ZMod D) :
    ((Ico b (b + Y)).filter fun x : ℤ => (x : ZMod D) = r).card ≤ Y / D + 1 := by
  have h := interval_count_product ({()} : Finset Unit) (fun _ => D) (fun _ => {r})
    (fun _ _ => hD) (by simp) b Y
  simpa using h

theorem residue_count_nat (b : σ → ℤ) (Y : σ → ℕ) {D : ℕ} (B : Finset (σ → ZMod D))
    (hD : 0 < D) :
    ((rect b Y).filter fun x => (fun i => (x i : ZMod D)) ∈ B).card ≤
      B.card * ∏ i, (Y i / D + 1) := by
  classical
  let π := fun (x : σ → ℤ) (i : σ) => (x i : ZMod D)
  have hh (r : σ → ZMod D) :
      ((rect b Y).filter fun x => π x = r).card ≤ ∏ i, (Y i / D + 1) := by
    let F := fun i => (Ico (b i) (b i + Y i)).filter (fun t : ℤ => (t : ZMod D) = r i)
    have he : ((rect b Y).filter fun x => π x = r) = Fintype.piFinset F := by
      ext x
      simp only [rect, Fintype.mem_piFinset, F, mem_filter, π, funext_iff, forall_and]
    rw [he, Fintype.card_piFinset]
    exact prod_le_prod (fun i _ => interval_count hD (b i) (Y i) (r i))
  rw [← sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum (fun r _ => hh r)).trans_eq (by simp)

theorem residue_count (b : σ → ℤ) (Y : σ → ℕ) {D : ℕ} (B : Finset (σ → ZMod D))
    (hD : 0 < D) (hY : ∀ i, D ≤ Y i) :
    (((rect b Y).filter fun x => (fun i => (x i : ZMod D)) ∈ B).card : ℝ) ≤
      2 ^ Fintype.card σ * ((B.card : ℝ) / (D : ℝ) ^ Fintype.card σ) * ∏ i, (Y i : ℝ) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hcoord (i : σ) : ((Y i / D + 1 : ℕ) : ℝ) ≤ 2 * (Y i : ℝ) / D := by
    have hone : (1:ℝ) ≤ (Y i : ℝ) / D := (one_le_div hD').mpr (by exact_mod_cast hY i)
    have hdiv : ((Y i / D : ℕ) : ℝ) ≤ (Y i : ℝ) / D := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]
    linarith only [hdiv, hone]
  have h := Nat.cast_le (α := ℝ) |>.mpr (residue_count_nat b Y B hD)
  rw [Nat.cast_mul, Nat.cast_prod] at h
  refine h.trans ?_
  calc
    _ ≤ (B.card : ℝ) * ∏ i, (2 * (Y i : ℝ) / D) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcoord i))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, card_univ]
      ring

noncomputable def pairs (b : σ → ℤ) (Y : σ → ℕ) (S : Finset ℕ) (P : ℕ → (σ → ℤ) → Prop) :
    Finset ((σ → ℤ) × ℕ) :=
  (rect b Y ×ˢ S).filter (fun z => P z.2 z.1)

theorem pairs_count_of_density (b : σ → ℤ) (Y : σ → ℕ) (S : Finset ℕ)
    (P : ℕ → (σ → ℤ) → Prop) (ρ : ℕ → ℝ) {K : ℝ}
    (hD : ∀ D ∈ S, 0 < D) (hY : ∀ D ∈ S, ∀ i, D ≤ Y i)
    (hB : ∀ D ∈ S, ∃ B : Finset (σ → ZMod D), (∀ x, P D x → (fun i => (x i : ZMod D)) ∈ B) ∧
      (B.card : ℝ) / (D : ℝ) ^ Fintype.card σ ≤ ρ D)
    (hρ : ∑ D ∈ S, ρ D ≤ K) :
    ((pairs b Y S P).card : ℝ) ≤ 2 ^ Fintype.card σ * K * ∏ i, (Y i : ℝ) := by
  classical
  have hsum : ((pairs b Y S P).card : ℝ) =
      ∑ D ∈ S, (((rect b Y).filter (P D)).card : ℝ) := by
    rw [pairs, natCast_card_filter, sum_product, sum_comm]
    simp only [sum_boole]
  rw [hsum]
  have hprod : 0 ≤ ∏ i, (Y i : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    _ ≤ ∑ D ∈ S, 2 ^ Fintype.card σ * ρ D * ∏ i, (Y i : ℝ) := by
      apply sum_le_sum
      intro D h
      obtain ⟨B,hx,hBρ⟩ := hB D h
      have hsub : (rect b Y).filter (P D) ⊆
          (rect b Y).filter fun x => (fun i => (x i : ZMod D)) ∈ B := by
        intro x hmem
        obtain ⟨h1,h2⟩ := mem_filter.mp hmem
        exact mem_filter.mpr ⟨h1,hx x h2⟩
      refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((residue_count b Y B (hD D h) (hY D h)).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBρ (by positivity)) hprod
    _ = 2 ^ Fintype.card σ * (∑ D ∈ S, ρ D) * ∏ i, (Y i : ℝ) := by rw [← sum_mul, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (by positivity)) hprod

theorem polynomial_pairs_count {ι : Type*} (f : ι → MvPolynomial σ ℤ)
    (b : σ → ℤ) (Y : σ → ℕ) (S : Finset ℕ) {K : ℝ}
    (hD : ∀ D ∈ S, 0 < D) (hY : ∀ D ∈ S, ∀ i, D ≤ Y i)
    (hρ : ∑ D ∈ S, density f D ≤ K) :
    ((pairs b Y S (fun D x => ∀ j, (D:ℤ) ∣ MvPolynomial.eval x (f j))).card : ℝ) ≤
      2 ^ Fintype.card σ * K * ∏ i, (Y i : ℝ) := by
  apply pairs_count_of_density b Y S _ (density f) hD hY _ hρ
  intro D h
  let : NeZero D := ⟨(hD D h).ne'⟩
  exact ⟨zeroes f D, fun x hx => (mem_zeroes_int f D x).mpr hx, (density_eq f D).symm.le⟩

end MaynardMinorBox

namespace MaynardLargeGcd

open Finset MaynardMinorBox
open scoped Classical

variable {T L : ℕ}

theorem divisor_or_large_prime (L : ℕ) (hT : 1 ≤ T) {g : ℕ} (hg : T < g) :
    (∃ D ∈ Ioc T L, D ∣ g) ∨ ∃ p : ℕ, p ∣ g ∧ p.Prime ∧ L < T*p := by
  let A := (Icc 1 T).filter (fun a => a ∣ g)
  have hA : A.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hT⟩,one_dvd _⟩⟩
  let a := A.max' hA
  have ha : a ∈ A := A.max'_mem hA
  obtain ⟨haI,hag⟩ := mem_filter.mp ha
  obtain ⟨ha1,haT⟩ := mem_Icc.mp haI
  obtain ⟨p,hp,hpg,hap⟩ := Nat.exists_prime_and_dvd_and_dvd_div hag (haT.trans_lt hg).ne
  have hapg : a*p ∣ g := by
    have h := mul_dvd_mul_right hap p
    rwa [Nat.div_mul_cancel hpg] at h
  by_cases h : a*p ≤ L
  · left
    refine ⟨a*p,mem_Ioc.mpr ⟨?_,h⟩,hapg⟩
    have hgt : a < a*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ha1
    by_contra! hle
    have hmem : a*p ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1.trans hgt.le,hle⟩,hapg⟩
    exact (not_lt_of_ge (A.le_max' _ hmem)) hgt
  · exact Or.inr ⟨p,hpg,hp,(lt_of_not_ge h).trans_le (Nat.mul_le_mul_right p haT)⟩

theorem exceptional_count {α : Type*} (X : Finset α) (g : α → ℕ) (P : ℕ → α → Prop)
    (hT : 1 ≤ T) (hTL : T < L) (hP : ∀ x ∈ X, ∀ D : ℕ, D ∣ g x → P D x) :
    (X.filter (fun x => g x = 0 ∨ T < g x)).card ≤
      ((X ×ˢ Ioc T L).filter (fun z => P z.2 z.1)).card +
      (X.filter (fun x => g x ≠ 0 ∧ ∃ p : ℕ, p ∣ g x ∧ p.Prime ∧ L < T*p)).card := by
  classical
  let A := (X ×ˢ Ioc T L).filter (fun z => P z.2 z.1)
  let B := X.filter (fun x => g x ≠ 0 ∧ ∃ p : ℕ, p ∣ g x ∧ p.Prime ∧ L < T*p)
  have hsub : X.filter (fun x => g x = 0 ∨ T < g x) ⊆ A.image Prod.fst ∪ B := by
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have hsmall (D : ℕ) (hD : D ∈ Ioc T L) (hd : D ∣ g x) : x ∈ A.image Prod.fst ∪ B :=
      mem_union_left _ (mem_image.mpr ⟨(x,D),mem_filter.mpr
        ⟨mem_product.mpr ⟨hx,hD⟩,hP x hx D hd⟩,rfl⟩)
    rcases hg with hz | hgt
    · exact hsmall L (mem_Ioc.mpr ⟨hTL,le_rfl⟩) (hz ▸ dvd_zero _)
    rcases divisor_or_large_prime L hT hgt with ⟨D,hD,hd⟩ | hp
    · exact hsmall D hD hd
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,by omega,hp⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem large_count {α : Type*} (X : Finset α) (g : α → ℕ) (hT : 1 ≤ T) (hTL : T < L) :
    (X.filter (fun x => T < g x)).card ≤
      ((X ×ˢ Ioc T L).filter (fun z => z.2 ∣ g z.1)).card +
      (X.filter (fun x => ∃ p : ℕ, p ∣ g x ∧ p.Prime ∧ L < T*p)).card := by
  classical
  have h := exceptional_count X g (fun D x => D ∣ g x) hT hTL (fun _ _ _ hd => hd)
  refine le_trans (card_le_card ?_) (h.trans (Nat.add_le_add ?_ (card_le_card ?_)))
  · intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,Or.inr hg⟩
  · exact le_of_eq (congrArg Finset.card (by ext x; simp only [mem_filter]))
  · intro x hx
    obtain ⟨hx,_,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hp⟩

theorem rectangle_count {σ : Type*} [Fintype σ] (b : σ → ℤ) (Y : σ → ℕ)
    (g : (σ → ℤ) → ℕ) (hT : 1 ≤ T) (hTL : T < L) :
    ((rect b Y).filter (fun x => g x = 0 ∨ T < g x)).card ≤
      (pairs b Y (Ioc T L) (fun D x => D ∣ g x)).card +
      ((rect b Y).filter (fun x => g x ≠ 0 ∧ ∃ p : ℕ, p ∣ g x ∧ p.Prime ∧ L < T*p)).card :=
  exceptional_count (rect b Y) g (fun D x => D ∣ g x) hT hTL (fun _ _ _ hd => hd)

end MaynardLargeGcd
