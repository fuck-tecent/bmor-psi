import Mathlib

/- A first nonzero weighted antidiagonal of the moment matrix.
The two weights cost rank(C) * 2^l homogeneous linear conditions each.
Multiplication by x+y moves the antidiagonal by one. In characteristic p,
the first nonzero antidiagonal has both indices < p, so the Euler
derivative detects every nonzero exponent difference on it. -/

namespace LucasLift
open Polynomial
open scoped BigOperators Matrix

variable {K : Type} [Field K] {a b : ℕ}

theorem masks {m : ℕ} (M : Matrix (Fin a) (Fin b) K) (y : Fin b → K)
    (h : M.rank * m < b) :
    ∃ v : Fin b → K, v ≠ 0 ∧
      ∀ s : ℕ, s < m → ∀ i, (∑ j, M i j * (v j * y j ^ s)) = 0 := by
  let ws (t : Fin m) : (Fin b → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun v j => v j * y j ^ t.val
      map_add' := by
        intro u v
        funext j
        exact add_mul _ _ _
      map_smul' := by
        intro c u
        funext j
        exact mul_assoc _ _ _ }
  let R := LinearMap.range M.mulVecLin
  let L : (Fin b → K) →ₗ[K] (Fin m → R) :=
    LinearMap.pi fun t => M.mulVecLin.rangeRestrict.comp (ws t)
  have hdim : Module.finrank K (Fin m → R) < Module.finrank K (Fin b → K) := by
    rw [Module.finrank_pi, Module.finrank_pi_fintype]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm, Matrix.rank] using h
  obtain ⟨v, hv, hv0⟩ : ∃ v, L v = 0 ∧ v ≠ 0 := by
    by_contra hh
    apply LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim
    apply bot_unique
    intro u hu
    rw [Submodule.mem_bot]
    exact not_ne_iff.mp fun hu' => hh ⟨u, LinearMap.mem_ker.mp hu, hu'⟩
  refine ⟨v, hv0, ?_⟩
  intro s hs i
  have eq : ((L v ⟨s, hs⟩ : R) : Fin a → K) = 0 :=
    congrArg Subtype.val (congrFun hv ⟨s, hs⟩)
  exact congrFun eq i

def mom (x u : Fin a → K) (y v : Fin b → K) (M : Matrix (Fin a) (Fin b) K)
    (r s : ℕ) : K :=
  ∑ i, ∑ j, (u i * x i ^ r) * (M i j * (v j * y j ^ s))

variable (x u : Fin a → K) (y v : Fin b → K) (M : Matrix (Fin a) (Fin b) K)

theorem some_moment (hx : Function.Injective x) (hy : Function.Injective y)
    (hu : u ≠ 0) (hv : v ≠ 0) (hM : ∀ i j, M i j ≠ 0) :
    ∃ d : ℕ, ∃ r s : ℕ, r + s = d ∧ mom x u y v M r s ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := not_forall.mp fun h => hu (funext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := not_forall.mp fun h => hv (funext h)
  by_contra hn
  have hzero : ∀ r s, mom x u y v M r s = 0 := by
    intro r s
    by_contra hh
    exact hn ⟨r+s,r,s,rfl,hh⟩
  have hyz : (fun t => (M i t) * v t) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy
    intro s
    have hxz : (fun j' => u j' * (∑ t, M j' t * (v t * y t ^ s.val))) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
      intro r
      rw [← hzero r.val s.val]
      unfold mom
      apply Finset.sum_congr rfl
      intro row _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro col _
      ring
    have heq : u i * (∑ t, M i t * (v t * y t ^ s.val)) = 0 := congrFun hxz i
    simpa only [mul_assoc] using (mul_eq_zero.mp heq).resolve_left hi
  exact (mul_ne_zero (hM i j) hj) (congrFun hyz j)

def margin (m : ℕ) (F : ℕ → ℕ → K) : Prop :=
  (∀ r s, r < m → F r s = 0) ∧ (∀ r s, s < m → F r s = 0)

theorem mom_margin {m : ℕ}
    (hu : ∀ r : ℕ, r < m → ∀ j, (∑ i, M i j * (u i * x i ^ r)) = 0)
    (hv : ∀ s : ℕ, s < m → ∀ i, (∑ j, M i j * (v j * y j ^ s)) = 0) :
    margin m (mom x u y v M) := by
  constructor
  · intro r s hr
    unfold mom
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = (∑ i, M i j * (u i * x i ^ r)) * (v j * y j ^ s) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hu r hr j, zero_mul]
  · intro r s hs
    unfold mom
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum, hv s hs i, mul_zero]

def shift (F : ℕ → ℕ → K) (r s : ℕ) : K := F (r + 1) s + F r (s + 1)

theorem shift_agree {F G : ℕ → ℕ → K} {m : ℕ} (d : ℕ)
    (he : ∀ r s, r + s ≤ d + m → F r s = G r s) :
    ∀ r s, r + s ≤ d → (shift^[m] F) r s = (shift^[m] G) r s := by
  induction m generalizing d with
  | zero =>
    intro r s hrs
    exact he r s hrs
  | succ m ih =>
    intro r s hrs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ht := ih (d + 1) (by intro i j hij; exact he i j (by omega))
    exact congrArg₂ (fun a b : K => a + b) (ht (r + 1) s (by omega))
      (ht r (s + 1) (by omega))

theorem shift_zero {F : ℕ → ℕ → K} {m : ℕ} (d : ℕ)
    (he : ∀ r s, r + s < d + m → F r s = 0) :
    ∀ r s, r + s < d → (shift^[m] F) r s = 0 := by
  induction m generalizing d with
  | zero =>
    intro r s hrs
    exact he r s hrs
  | succ m ih =>
    intro r s hrs
    rw [Function.iterate_succ_apply']
    have ht := ih (d + 1) (by intro i j hij; exact he i j (by omega))
    exact (congrArg₂ (fun a b : K => a + b) (ht (r + 1) s (by omega))
      (ht r (s + 1) (by omega))).trans (add_zero 0)

def twice (z : K) := z ^ 2 - 2

def twist (l : ℕ) (x : Fin a → K) (y : Fin b → K)
    (M : Matrix (Fin a) (Fin b) K) : Matrix (Fin a) (Fin b) K :=
  Matrix.of fun i j => M i j * twice^[l] (x i + y j)

theorem twist_zero (r s : ℕ) :
    mom x u y v (twist 0 x y M) r s = shift (mom x u y v M) r s := by
  unfold shift mom
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [twist, Matrix.of_apply, Function.iterate_zero_apply, pow_succ]
  ring

theorem twist_succ (l r s : ℕ) :
    mom x u y v (twist (l + 1) x y M) r s =
    mom x u y v (twist l x y (twist l x y M)) r s - 2 * mom x u y v M r s := by
  unfold mom
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [twist, Matrix.of_apply, Function.iterate_succ_apply', twice]
  ring

theorem first_antidiagonal (l d : ℕ)
    (h : ∀ r s, r + s < d + 2 ^ l → mom x u y v M r s = 0) :
    ∀ r s, r + s ≤ d →
      mom x u y v (twist l x y M) r s = (shift^[2 ^ l] (mom x u y v M)) r s := by
  induction l generalizing d M with
  | zero =>
    intro r s _
    exact twist_zero x u y v M r s
  | succ l ih =>
    rw [pow_succ, Nat.mul_two] at h ⊢
    have he := ih M (d + 2 ^ l) (by intro i j hij; exact h i j (by omega))
    have hz : ∀ i j, i + j < d + 2 ^ l → mom x u y v (twist l x y M) i j = 0 := by
      intro i j hij
      rw [he i j hij.le]
      exact shift_zero (d + 2 ^ l) (by intro r s hrs; exact h r s (by omega)) i j hij
    intro r s hrs
    have hpow : 0 < (2 : ℕ) ^ l := pow_pos (by omega) l
    rw [twist_succ, h r s (by omega), mul_zero, sub_zero,
        ih (twist l x y M) d hz r s hrs, Function.iterate_add_apply]
    exact shift_agree d he r s hrs

noncomputable def edge (F : ℕ → ℕ → K) (d t : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), monomial i (F (i + t) (d - i + t))

theorem coeff_edge (F : ℕ → ℕ → K) (d t i : ℕ) :
    (edge F d t).coeff i = if i ≤ d then F (i + t) (d - i + t) else 0 := by
  unfold edge
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

theorem edge_step {F : ℕ → ℕ → K} (d t : ℕ) (h : margin (t + 1) F) :
    edge (shift F) (d + 1) t = (X + 1) * edge F d (t + 1) := by
  rw [add_mul, one_mul]
  ext i
  cases i with
  | zero =>
    rw [coeff_add, coeff_X_mul_zero, zero_add, coeff_edge, coeff_edge,
      ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [Nat.zero_add, Nat.sub_zero, shift]
    rw [h.1 t _ (by omega), add_zero]
    rw [show d + 1 + t = d + (t + 1) by omega]
  | succ i =>
    rw [coeff_add, coeff_X_mul, coeff_edge, coeff_edge, coeff_edge]
    by_cases hi : i < d
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      unfold shift
      rw [add_comm]
      exact congrArg₂ (fun a b : K => a + b) (congrArg₂ F (by omega) (by omega))
        (congrArg₂ F (by omega) (by omega))
    · by_cases he : i = d
      · subst i
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        unfold shift
        rw [h.2 _ (d + 1 - (d + 1) + t) (by omega), zero_add]
        exact congrArg₂ F (by omega) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_add]

theorem shifted_margin {F : ℕ → ℕ → K} {t : ℕ} (h : margin (t + 1) F) :
    margin t (shift F) := by
  constructor
  · intro i j hi
    unfold shift
    rw [h.1 (i + 1) j (by omega), h.1 i (j + 1) (by omega), zero_add]
  · intro i j hj
    unfold shift
    rw [h.2 (i + 1) j (by omega), h.2 i (j + 1) (by omega), zero_add]

theorem edge_iter {F : ℕ → ℕ → K} {m : ℕ} (d : ℕ) (hm : margin m F) :
    edge (shift^[m] F) (d + m) 0 = (X + 1) ^ m * edge F d m := by
  induction m generalizing F d with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, show d + (m + 1) = d + 1 + m by omega,
      ih (d + 1) (shifted_margin hm), edge_step d m hm, ← mul_assoc, ← pow_succ]

theorem edge_bounds {F : ℕ → ℕ → K} {d : ℕ} {i : ℕ}
    (hi : i ∈ (edge F d 0).support) : i ≤ d ∧ F i (d - i) ≠ 0 := by
  rw [mem_support_iff, coeff_edge] at hi
  split at hi
  · exact ⟨by assumption, hi⟩
  · exact (hi rfl).elim

theorem edge_rank (d : ℕ)
    (hz : ∀ i j, i + j < d → mom x u y v M i j = 0) :
    (edge (mom x u y v M) d 0).support.card ≤ M.rank := by
  let S := (edge (mom x u y v M) d 0).support
  let U : Matrix S (Fin a) K := Matrix.of fun i j => u j * x j ^ i.val
  let V : Matrix (Fin b) S K := Matrix.of fun i j => v i * y i ^ (d - j.val)
  have hmat : ∀ i j : S, (U * (M * V)) i j = mom x u y v M i.val (d - j.val) := by
    intro i j
    unfold mom
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [Matrix.mul_apply, Finset.mul_sum]
    rfl
  have tri : (U * (M * V)).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := (edge_bounds j.property).1
    rw [hmat]
    exact hz _ _ (by omega)
  have hd : (U * (M * V)).det ≠ 0 := by
    apply tri.det_ne_zero_iff.mpr
    intro i
    change (U * (M * V)) i i ≠ 0
    rw [hmat]
    exact (edge_bounds i.property).2
  have hle := (Matrix.rank_mul_le_right U (M * V)).trans (Matrix.rank_mul_le_left M V)
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_coe] at hle
  exact hle

theorem euler_coeff (f : K[X]) (i j : ℕ) :
    (X * derivative f - C (i : K) * f).coeff j = f.coeff j * ((j : K) - (i : K)) := by
  cases j with
  | zero =>
    rw [coeff_sub, coeff_X_mul_zero, coeff_C_mul, Nat.cast_zero]
    ring
  | succ n =>
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem sparse {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (ZMod p)[X]) (hf : f ≠ 0)
    (hdeg : ∀ i ∈ f.support, i < p)
    (hm : (X + 1) ^ m ∣ f) : m + 1 ≤ f.support.card := by
  induction m generalizing f with
  | zero =>
    exact Finset.card_pos.mpr (Polynomial.nonempty_support_iff.mpr hf)
  | succ m ih =>
    obtain ⟨i, hi⟩ := Polynomial.nonempty_support_iff.mpr hf
    have hj' : ∃ j ∈ f.support, j ≠ i := by
      by_contra hn
      have he : f = monomial i (f.coeff i) := by
        ext j
        rw [coeff_monomial_apply]
        split
        · rename_i h
          rw [h]
        · rename_i h
          by_contra hc
          exact hn ⟨j, mem_support_iff.mpr hc, Ne.symm h⟩
      have heval : f.eval (-1) = 0 := by
        obtain ⟨q, hq⟩ := hm
        rw [hq]
        simp
      rw [he, eval_monomial] at heval
      exact mul_ne_zero (mem_support_iff.mp hi) (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero)) heval
    obtain ⟨j, hj, hji⟩ := hj'
    let g : (ZMod p)[X] := X * derivative f - C (i : ZMod p) * f
    have hg : g ≠ 0 := by
      have hn : (j : ZMod p) ≠ (i : ZMod p) := by
        intro h
        apply hji
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (hdeg j hj), ZMod.val_natCast_of_lt (hdeg i hi)] at hv
      intro h
      have h0 : g.coeff j = 0 := by rw [h, coeff_zero]
      dsimp only [g] at h0
      rw [euler_coeff] at h0
      exact mul_ne_zero (mem_support_iff.mp hj) (sub_ne_zero.mpr hn) h0
    have hs : g.support ⊆ f.support.erase i := by
      intro r hr
      have hx := mem_support_iff.mp hr
      dsimp only [g] at hx
      rw [euler_coeff] at hx
      refine Finset.mem_erase.mpr ⟨?_, mem_support_iff.mpr ?_⟩
      · intro er
        rw [er, sub_self, mul_zero] at hx
        exact hx rfl
      · intro er
        rw [er, zero_mul] at hx
        exact hx rfl
    have hgd : (X + 1) ^ m ∣ g := by
      apply dvd_sub
      · exact dvd_mul_of_dvd_right (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hm) _
      · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_succ m)).trans hm) _
    have hh := ih g hg (fun r hr => hdeg r (Finset.mem_erase.mp (hs hr)).2) hgd
    have hc := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hi] at hc
    omega

theorem cert {p : ℕ} [Fact p.Prime] (Xv : Fin a → ZMod p) (Yv : Fin b → ZMod p)
    (M : Matrix (Fin a) (Fin b) (ZMod p)) (l : ℕ)
    (hx : Function.Injective Xv) (hy : Function.Injective Yv) (hM : ∀ i j, M i j ≠ 0)
    (ha : M.rank * 2 ^ l < a) (hb : M.rank * 2 ^ l < b) :
    2 ^ l + 1 ≤ (twist l Xv Yv M).rank := by
  classical
  obtain ⟨u, hu, hu'⟩ := masks (m := 2 ^ l) Mᵀ Xv (by rwa [Matrix.rank_transpose])
  obtain ⟨v, hv, hv'⟩ := masks (m := 2 ^ l) M Yv hb
  let F := mom Xv u Yv v M
  let m := 2 ^ l
  have hm : margin m F := mom_margin Xv u Yv v M hu' hv'
  have hex := some_moment Xv u Yv v M hx hy hu hv hM
  let d := Nat.find hex
  obtain ⟨r, s, hrs, hn⟩ := Nat.find_spec hex
  change r + s = d at hrs
  change F r s ≠ 0 at hn
  have hmin : ∀ i j, i + j < d → F i j = 0 := by
    intro i j hij
    by_contra hh
    exact Nat.find_min hex hij ⟨i, j, rfl, hh⟩
  have hr : m ≤ r := le_of_not_gt (fun h => hn (hm.1 r s h))
  have hs : m ≤ s := le_of_not_gt (fun h => hn (hm.2 r s h))
  let e := d - m - m
  have hde : e + m + m = d := by omega
  have hbase : edge F e m ≠ 0 := by
    intro h
    have ht : (edge F e m).coeff (r - m) = 0 := by rw [h, coeff_zero]
    rw [coeff_edge, ite_eq_left (by omega), Nat.sub_add_cancel hr,
        show e - (r - m) + m = s by omega] at ht
    exact hn ht
  let A := twist l Xv Yv M
  let G := mom Xv u Yv v A
  have he : ∀ i j, i + j ≤ e + m → G i j = (shift^[m] F) i j :=
    first_antidiagonal Xv u Yv v M l (e + m) (by
      intro i j hij
      apply hmin
      change i + j < e + m + m at hij
      omega)
  have hg0 : ∀ i j, i + j < e + m → G i j = 0 := by
    intro i j hij
    rw [he i j hij.le]
    exact shift_zero (e + m) (by intro a' b' hab; exact hmin a' b' (by omega)) i j hij
  have hpoly : edge G (e + m) 0 = (X + 1) ^ m * edge F e m := by
    rw [← edge_iter e hm]
    ext i
    rw [coeff_edge, coeff_edge]
    split
    · exact he _ _ (by omega)
    · rfl
  have hg : edge G (e + m) 0 ≠ 0 := by
    rw [hpoly]
    have hX : (X + 1 : (ZMod p)[X]) ≠ 0 := by
      intro hz
      apply (one_ne_zero : (1 : ZMod p) ≠ 0)
      calc
        1 = (X + 1 : (ZMod p)[X]).eval 0 := by rw [eval_add, eval_X, eval_one, zero_add]
        _ = 0 := by rw [hz, eval_zero]
    exact mul_ne_zero (pow_ne_zero m hX) hbase
  have hgdeg : ∀ i ∈ (edge G (e + m) 0).support, i < p := by
    intro i hi
    obtain ⟨hil, hne⟩ := edge_bounds hi
    by_contra! hpi
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hpow : ∀ t, Xv t ^ i = Xv t ^ (i - p + 1) := by
      intro t
      calc
        _ = Xv t ^ (i - p) * Xv t ^ p := by rw [← pow_add, Nat.sub_add_cancel hpi]
        _ = _ := by rw [ZMod.pow_card, pow_succ]
    apply hne
    have hz := hg0 (i - p + 1) (e + m - i) (by omega)
    dsimp only [G, mom] at hz ⊢
    simp_rw [hpow]
    exact hz
  have hdv : (X + 1) ^ m ∣ edge G (e + m) 0 := ⟨edge F e m, hpoly⟩
  exact (sparse _ hg hgdeg hdv).trans (edge_rank Xv u Yv v A (e + m) hg0)

end LucasLift

theorem Conjectures.PrimeCertificates.LucasProjectiveRank : (by
  classical
  exact
    ∀ (p l a b : ℕ) [Fact (Nat.Prime p)] (x : Fin a → ZMod p) (y : Fin b → ZMod p)
        (C : Matrix (Fin a) (Fin b) (ZMod p)),
      1 ≤ l → Function.Injective x → Function.Injective y → (∀ i j, C i j ≠ 0) →
      let m := 2 ^ l
      let k := C.rank
      k * m < a → k * m < b → k * m < p →
      let g := fun z : ZMod p => z ^ 2 - 2
      let A : Matrix (Fin a) (Fin b) (ZMod p) := fun i j => C i j * g^[l] (x i + y j)
      m + 1 ≤ A.rank) := by
  classical
  intro p l a b hp x y M _ hx hy hM
  dsimp only
  intro ha hb _
  exact LucasLift.cert x y M l hx hy hM ha hb
