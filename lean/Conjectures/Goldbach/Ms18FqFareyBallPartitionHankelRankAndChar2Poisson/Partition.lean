import Mathlib
namespace BallProof
open Polynomial
noncomputable section
variable {F : Type} [Field F] {Q a b : F[X]} {l N : ℕ}

def topC (Q : F[X]) : F[X] →ₗ[F] F :=
  ((lcoeff F Q.natDegree).comp (LinearMap.mulLeft F X)).comp (modByMonicHom Q)

def rat (Q a : F[X]) : F[X] →ₗ[F] F :=
  (topC Q).comp (LinearMap.mulRight F a)

lemma kill (hQ : Q.Monic) (h : Q ∣ b) : topC Q b = 0 := by
  change (X * (b %ₘ Q)).coeff Q.natDegree = 0
  rw [(modByMonic_eq_zero_iff_dvd hQ).mpr h, mul_zero, coeff_zero]

lemma detect (hQ : Q.Monic) (h : ∀ i : ℕ, i < Q.natDegree → rat Q a (X ^ i) = 0) :
    Q ∣ a := by
  rw [← modByMonic_eq_zero_iff_dvd hQ]
  let r := a %ₘ Q
  change r = 0
  by_contra hr
  have hd : r.natDegree < Q.natDegree := by
    have ht : r.degree < Q.degree := degree_modByMonic_lt a hQ
    rwa [degree_eq_natDegree hr, degree_eq_natDegree hQ.ne_zero, Nat.cast_lt] at ht
  let i := Q.natDegree - 1 - r.natDegree
  have hi : i + r.natDegree + 1 = Q.natDegree := by unfold i; omega
  have hp : (X ^ i * r).natDegree = i + r.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hr, natDegree_X_pow]
  have hz : topC Q (X ^ i * r) = 0 := by
    have ht := kill hQ (dvd_mul_of_dvd_right (dvd_modByMonic_sub a Q) (X ^ i))
    rw [mul_sub, map_sub, sub_eq_zero] at ht
    exact ht.trans (h i (by omega))
  change (X * ((X ^ i * r) %ₘ Q)).coeff Q.natDegree = 0 at hz
  rw [(modByMonic_eq_self_iff hQ).mpr (degree_lt_degree (by omega)), ← hi,
    coeff_X_mul, ← hp] at hz
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) hr) hz

lemma rat_unique (hQ : Q.Monic) (ha : a.degree < Q.degree) (hb : b.degree < Q.degree)
    (h : ∀ i : ℕ, i < Q.natDegree → rat Q a (X ^ i) = rat Q b (X ^ i)) : a = b := by
  have hd : Q ∣ a - b := by
    apply detect hQ
    intro i hi
    simp only [rat, LinearMap.comp_apply, LinearMap.mulRight_apply] at h ⊢
    rw [mul_sub, map_sub, sub_eq_zero]
    exact h i hi
  have he := (modByMonic_eq_zero_iff_dvd hQ).mpr hd
  rw [(modByMonic_eq_self_iff hQ).mpr (degree_sub_le _ _ |>.trans_lt (max_lt ha hb))] at he
  exact sub_eq_zero.mp he

lemma represent [Fintype F] (hQ : Q.Monic) (L : F[X] →ₗ[F] F) :
    ∃ a : F[X], a.degree < Q.degree ∧
      ∀ i : ℕ, i < Q.natDegree → L (X ^ i) = rat Q a (X ^ i) := by
  classical
  let e := degreeLTEquiv F Q.natDegree
  let f : (Fin Q.natDegree → F) → Fin Q.natDegree → F :=
    fun x i => rat Q (e.symm x).val (X ^ (i : ℕ))
  have hd (x) : (e.symm x).val.degree < Q.degree := by
    rw [degree_eq_natDegree hQ.ne_zero]
    exact mem_degreeLT.mp (e.symm x).property
  have hin : Function.Injective f := by
    intro x y he
    apply e.symm.injective
    apply Subtype.ext
    exact rat_unique hQ (hd x) (hd y) fun i hi => congrFun he ⟨i, hi⟩
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective hin) (fun i => L (X ^ (i : ℕ)))
  exact ⟨_, hd x, fun i hi => (congrFun hx ⟨i, hi⟩).symm⟩

def ann (L : F[X] →ₗ[F] F) (l : ℕ) (Q : F[X]) : Prop :=
  ∀ i : ℕ, i < l → L (X ^ i * Q) = 0

lemma small [Fintype F] (L : F[X] →ₗ[F] F) (l : ℕ) :
    ∃ Q : F[X], Q ≠ 0 ∧ ann L l Q ∧ Q.natDegree ≤ l := by
  classical
  let e := degreeLTEquiv F (l+1)
  let f : (Fin (l+1) → F) → Fin l → F := fun x i => L (X ^ (i : ℕ) * (e.symm x).val)
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact pow_lt_pow_right₀ (Fintype.one_lt_card) (by omega))
  let p := e.symm x - e.symm y
  have hn : p.val ≠ 0 := fun hz => hxy (e.symm.injective (sub_eq_zero.mp (Subtype.ext hz : p = 0)))
  refine ⟨_, hn, ?_, ?_⟩
  · intro i hi
    change L (X ^ i * ((e.symm x).val - (e.symm y).val)) = 0
    rw [mul_sub, map_sub, sub_eq_zero]
    exact congrFun he ⟨i, hi⟩
  · have ht := mem_degreeLT.mp p.property
    rw [degree_eq_natDegree hn, Nat.cast_lt] at ht
    omega

lemma minimal [Fintype F] (L : F[X] →ₗ[F] F) (l : ℕ) :
    ∃ Q : F[X], Q.Monic ∧ ann L l Q ∧ Q.natDegree ≤ l ∧
      ∀ R : F[X], R ≠ 0 → ann L l R → Q.natDegree ≤ R.natDegree := by
  classical
  obtain ⟨R,hr,ha,hl⟩ := small L l
  have ex : ∃ n : ℕ, ∃ p : F[X], p ≠ 0 ∧ ann L l p ∧ p.natDegree = n :=
    ⟨_,R,hr,ha,rfl⟩
  obtain ⟨p,hp,ht,he⟩ := Nat.find_spec ex
  refine ⟨_, monic_mul_leadingCoeff_inv hp, ?_, ?_⟩
  · intro i hi
    rw [← mul_assoc, mul_comm _ (C _), ← smul_eq_C_mul, map_smul, ht i hi, smul_zero]
  · rw [mul_comm p, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp)), he]
    exact ⟨(Nat.find_min' ex ⟨R,hr,ha,rfl⟩).trans hl,
      fun S hs hs' => Nat.find_min' ex ⟨S,hs,hs',rfl⟩⟩

lemma extend {L : F[X] →ₗ[F] F} (h : ∀ i : ℕ, i < l → L (X ^ i) = 0)
    (hb : b.degree < ↑l) : L b = 0 := by
  by_cases hn : b = 0
  · simp [hn]
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hb
  rw [b.as_sum_range_C_mul_X_pow' hb, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← smul_eq_C_mul, map_smul, h i (Finset.mem_range.mp hi), smul_zero]

lemma agreement {L : F[X] →ₗ[F] F} (hQ : Q.Monic) (hA : ann L l Q)
    (h : ∀ i : ℕ, i < Q.natDegree → L (X ^ i) = rat Q a (X ^ i)) :
    ∀ i : ℕ, i < l + Q.natDegree → L (X ^ i) = rat Q a (X ^ i) := by
  intro i hi
  by_cases ht : i < Q.natDegree
  · exact h i ht
  let D := L - rat Q a
  have hd : ∀ j : ℕ, j < Q.natDegree → D (X ^ j) = 0 :=
    fun j hj => sub_eq_zero.mpr (h j hj)
  have he : ∀ j : ℕ, j < l → (D.comp (LinearMap.mulRight F Q)) (X ^ j) = 0 := by
    intro j hj
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, D, LinearMap.sub_apply,
      hA j hj, rat, zero_sub, neg_eq_zero]
    exact kill hQ (dvd_mul_of_dvd_left (dvd_mul_left Q _) _)
  have hr := degree_modByMonic_lt (X ^ i) hQ
  rw [degree_eq_natDegree hQ.ne_zero] at hr
  have hu : ((X ^ i : F[X]) /ₘ Q).degree < ↑l := by
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt, natDegree_divByMonic _ hQ, natDegree_X_pow]
    omega
  have hv := extend he hu
  change D ((X ^ i /ₘ Q) * Q) = 0 at hv
  apply sub_eq_zero.mp
  change D (X ^ i) = 0
  rw [← modByMonic_add_div (X ^ i) Q, map_add, extend hd hr, mul_comm Q, hv, zero_add]

def agrees (L : F[X] →ₗ[F] F) (l : ℕ) (Q a : F[X]) :=
  ∀ i : ℕ, i < l + Q.natDegree → L (X ^ i) = rat Q a (X ^ i)

variable {L : F[X] →ₗ[F] F} {R : F[X]}

lemma transfer (h : agrees L l Q a) (i : ℕ) (hi : i + R.natDegree < l + Q.natDegree) :
    L (X ^ i * R) = topC Q (X ^ i * (R * a)) := by
  have hd : (X ^ i * R).degree < ↑(l + Q.natDegree) := by
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; exact hi)
  have he := extend (L := L - rat Q a) (fun j hj => sub_eq_zero.mpr (h j hj)) hd
  simp only [LinearMap.sub_apply, rat, LinearMap.comp_apply, LinearMap.mulRight_apply,
    sub_eq_zero, mul_assoc] at he
  exact he

lemma ann_of (hQ : Q.Monic) (h : agrees L l Q a)
    (hr : R.natDegree ≤ Q.natDegree) (hd : Q ∣ R * a) : ann L l R := by
  intro i hi
  rw [transfer h i (by omega : i + R.natDegree < l + Q.natDegree)]
  exact kill hQ (dvd_mul_of_dvd_right hd _)

lemma cop (hQ : Q.Monic) (h : agrees L l Q a)
    (hm : ∀ R : F[X], R ≠ 0 → ann L l R → Q.natDegree ≤ R.natDegree) :
    IsCoprime a Q := by
  apply isCoprime_of_dvd _ _ (fun hh => hQ.ne_zero hh.2)
  rintro z hz hn ⟨b,hb⟩ ⟨r,hr⟩
  have hn' : r ≠ 0 := fun hh => hQ.ne_zero (by rw [hr,hh,mul_zero])
  have hp : z.natDegree ≠ 0 := by
    intro he
    apply hz
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hn, he, Nat.cast_zero])
  have he : Q.natDegree = z.natDegree + r.natDegree := by rw [hr,natDegree_mul hn hn']
  have hd : Q ∣ r * a := ⟨b, by rw [hb,hr]; ring⟩
  have := hm r hn' (ann_of hQ h (by omega) hd)
  omega

lemma forces (hQ : Q.Monic) (h : agrees L l Q a) (hc : IsCoprime a Q)
    (hl : Q.natDegree ≤ l) (hr : R.natDegree ≤ l) (ha : ann L l R) : Q ∣ R := by
  apply hc.symm.dvd_of_dvd_mul_right
  apply detect hQ
  intro i hi
  exact (transfer h i (by omega : i + R.natDegree < l + Q.natDegree)).symm.trans
    (ha i (by omega))

lemma same (hQ : Q.Monic) (h : agrees L l Q a) (hc : IsCoprime a Q)
    (hl : Q.natDegree ≤ l) (hR : R.Monic) (h' : agrees L l R b)
    (hc' : IsCoprime b R) (hr : R.natDegree ≤ l) : R = Q := by
  have hv := forces hQ h hc hl hr (ann_of hR h' le_rfl (dvd_mul_right R b))
  have hw := forces hR h' hc' hr hl (ann_of hQ h le_rfl (dvd_mul_right Q a))
  exact eq_of_monic_of_dvd_of_natDegree_le hQ hR hv (natDegree_le_of_dvd hw hQ.ne_zero)

def seqL (α : Fin N → F) : F[X] →ₗ[F] F :=
  ∑ j : Fin N, α j • lcoeff F j.val

lemma atpow (α : Fin N → F) (i : Fin N) : seqL α (X ^ i.val) = α i := by
  simp [seqL, LinearMap.sum_apply, lcoeff_apply, coeff_X_pow, Fin.val_inj]

def seqR (N : ℕ) (a Q : F[X]) : Fin N → F := fun i => rat Q a (X ^ i.val)

lemma ofdata {α β : Fin N → F} (hl : Q.natDegree ≤ N / 2)
    (hz : ∀ i : Fin N, i.val < min N (N / 2 + Q.natDegree) → β i = 0)
    (he : α = seqR N a Q + β) : agrees (seqL α) (N / 2) Q a := by
  intro i hi
  let j : Fin N := ⟨i,by omega⟩
  change seqL α (X ^ j.val) = seqR N a Q j
  rw [atpow]
  exact (congrFun he j).trans (by rw [Pi.add_apply, hz j (by dsimp [j]; omega), add_zero])
end
end BallProof
open BallProof in
theorem uniquePart : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let _q : ℕ := Fintype.card F
  let _ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
    (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
  (∀ N : ℕ,
    let l0 : ℕ := N / 2
    (∀ α : Fin N → F,
      ∃! p : Polynomial F × Polynomial F × (Fin N → F),
        p.1.Monic ∧
        p.1.natDegree ≤ l0 ∧
        p.2.1.degree < p.1.degree ∧
        IsCoprime p.2.1 p.1 ∧
        (∀ i : Fin N, (i : ℕ) < min N (l0 + p.1.natDegree) → p.2.2 i = 0) ∧
        α = laurentPrefix N p.2.1 p.1 + p.2.2))) := by
  intro F inst ft q ofVec laurentPrefix N l0 α
  obtain ⟨Q,hQ,hA,hL,hm⟩ := minimal (seqL α) (N / 2)
  obtain ⟨a,ha,he⟩ := represent hQ (seqL α)
  have h : agrees (seqL α) (N / 2) Q a := agreement hQ hA he
  have hc := cop hQ h hm
  refine ⟨(Q,a,α - seqR N a Q), ⟨hQ,hL,ha,hc,?_,?_⟩,?_⟩
  · intro i hi
    change α i - seqR N a Q i = 0
    apply sub_eq_zero.mpr
    exact (atpow α i).symm.trans (h i.val (lt_min_iff.mp hi).2)
  · change α = seqR N a Q + (α - seqR N a Q)
    exact (add_sub_cancel _ _).symm
  · rintro ⟨R,b,β⟩ ⟨hR,hr,hb,hc',hz,he'⟩
    change α = seqR N b R + β at he'
    change R.Monic at hR
    change R.natDegree ≤ N / 2 at hr
    change b.degree < R.degree at hb
    change IsCoprime b R at hc'
    have h' := ofdata hr hz he'
    have eqR := same hQ h hc hL hR h' hc' hr
    subst R
    have eqb : b = a := rat_unique hQ hb ha fun i hi =>
      (h' i (by omega)).symm.trans (h i (by omega))
    subst b
    have eqβ : β = α - seqR N a Q := by rw [he',add_sub_cancel_left]
    rw [eqβ]
