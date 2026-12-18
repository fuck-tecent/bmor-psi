import Mathlib
import Conjectures.BenGreen.U4Lower.Ball
import Conjectures.BenGreen.U4Lower.PolyDeg

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 1: Encoding function `encFun` and `U^{s+1}` norm lower bound -/

abbrev EncX (p n : ℕ) := Fin n → ZMod p
abbrev EncZ (p s n R : ℕ) := Fin (s - 1) → Fin n → Fin R → ZMod p

/-- Shortcut `Fintype` instance for 3-indexed `ZMod p` arrays so 4-deep Pi types synthesize cleanly. -/
instance instFintypeFin3ZMod (a b c p : ℕ) [NeZero p] :
    Fintype (Fin a → Fin b → Fin c → ZMod p) :=
  @Pi.instFintype _ _ _ _ (fun _ => inferInstance)

/-- Multilinear phase polynomial `Ψ_i(y) = ∑_{r < R} ∏_{j < s - 1} y j i r` of degree `s - 1`. -/
def psiPoly (p s n R : ℕ) (i : Fin n)
    (y : Fin (s - 1) → Fin n → Fin R → ZMod p) : ZMod p :=
  ∑ r : Fin R, ∏ j : Fin (s - 1), y j i r

/-- Encoded bounded function `f(x, y) = 1_A(x) * e(∑_i g(x)_i * Ψ_i(y))`. -/
def encFun {p : ℕ} [NeZero p] (s n R : ℕ)
    (A : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → (Fin n → ZMod p))
    (xy : (Fin n → ZMod p) × (Fin (s - 1) → Fin n → Fin R → ZMod p)) : ℂ :=
  if xy.1 ∈ A then eChar (∑ i : Fin n, g xy.1 i * psiPoly p s n R i xy.2) else 0

lemma encFun_norm_le_one {p : ℕ} [NeZero p] (s n R : ℕ)
    (A : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → (Fin n → ZMod p))
    (xy : (Fin n → ZMod p) × (Fin (s - 1) → Fin n → Fin R → ZMod p)) :
    ‖encFun s n R A g xy‖ ≤ 1 := by
  simp only [encFun]
  split_ifs
  · exact (norm_eChar _).le
  · simp

/-- Exact cube expansion of the `foldr` Gowers differencing operator on any `AddCommGroup V`. -/
lemma foldr_gowers_eq_prod_cube {V : Type*} [AddCommGroup V] (f : V → ℂ) :
    ∀ (k : ℕ) (h : Fin k → V) (v : V),
      (List.ofFn h).foldr (fun u F w => F w * star (F (w + u))) f v =
        ∏ ω : Fin k → Bool,
          if (Finset.univ.filter fun j : Fin k => ω j = true).card % 2 = 0 then
            f (cubePt v h ω)
          else
            star (f (cubePt v h ω))
  | 0, h, v => by
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    rw [List.ofFn_zero, List.foldr_nil, huniq, Finset.prod_singleton]
    simp [cubePt]
  | k + 1, h, v => by
    rw [List.ofFn_succ, List.foldr_cons]
    rw [foldr_gowers_eq_prod_cube f k (fun j => h j.succ) v,
        foldr_gowers_eq_prod_cube f k (fun j => h j.succ) (v + h 0)]
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ω => (ω 0, fun j => ω j.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun ω => by ext i; refine Fin.cases (by simp) (fun j => by simp) i
        right_inv := fun ⟨b, ω'⟩ => by refine Prod.ext (by simp) (funext fun j => by simp) }
    conv_rhs => rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩
    congr 1
    · refine Finset.prod_congr rfl fun ω' _ => ?_
      have hfilt : (Finset.univ.filter fun j : Fin (k + 1) => e.symm (false, ω') j = true) =
          (Finset.univ.filter fun j : Fin k => ω' j = true).map emb := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp [e, emb, Fin.succ_ne_zero]
        · simp [e, emb]
      have hcard : (Finset.univ.filter fun j : Fin (k + 1) => e.symm (false, ω') j = true).card =
          (Finset.univ.filter fun j : Fin k => ω' j = true).card := by
        rw [hfilt, Finset.card_map]
      have hpt : cubePt v h (e.symm (false, ω')) = cubePt v (fun j => h j.succ) ω' := by
        simp only [cubePt, Fin.sum_univ_succ, e, Equiv.coe_fn_symm_mk, Fin.cons_zero,
          Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hcard, hpt]
    · rw [star_prod]
      refine Finset.prod_congr rfl fun ω' _ => ?_
      have hfilt : (Finset.univ.filter fun j : Fin (k + 1) => e.symm (true, ω') j = true) =
          insert 0 ((Finset.univ.filter fun j : Fin k => ω' j = true).map emb) := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp [e, emb]
        · simp [e, emb, Fin.succ_ne_zero]
      have hnot0 : (0 : Fin (k + 1)) ∉ (Finset.univ.filter fun j : Fin k => ω' j = true).map emb := by
        simp [emb, Fin.succ_ne_zero]
      have hcard : (Finset.univ.filter fun j : Fin (k + 1) => e.symm (true, ω') j = true).card =
          (Finset.univ.filter fun j : Fin k => ω' j = true).card + 1 := by
        rw [hfilt, Finset.card_insert_of_notMem hnot0, Finset.card_map]
      have hpt : cubePt v h (e.symm (true, ω')) = cubePt (v + h 0) (fun j => h j.succ) ω' := by
        simp only [cubePt, Fin.sum_univ_succ, e, Equiv.coe_fn_symm_mk, Fin.cons_zero,
          Fin.cons_succ, ↓reduceIte, add_assoc]
      rw [hcard, hpt]
      by_cases hpar : (Finset.univ.filter fun j : Fin k => ω' j = true).card % 2 = 0
      · have hodd : ¬ ((Finset.univ.filter fun j : Fin k => ω' j = true).card + 1) % 2 = 0 := by omega
        simp only [hpar, hodd, ↓reduceIte]
      · have heven : ((Finset.univ.filter fun j : Fin k => ω' j = true).card + 1) % 2 = 0 := by omega
        simp only [hpar, heven, ↓reduceIte, star_star]

/-- Unified `U^{s+1}` Gowers norm lower bound for `encFun` for all `s ≥ 2` and `R ≥ 1`. -/
theorem encFun_gowers_norm_ge {p s n R : ℕ} [Fact p.Prime] (hs : 2 ≤ s)
    (A : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → (Fin n → ZMod p))
    (q : ℝ)
    (hcubes : q ^ n * ((p : ℝ) ^ n) ^ (s + 2) ≤
      ((Finset.univ.filter fun p_xh : (Fin n → ZMod p) × (Fin (s + 1) → Fin n → ZMod p) =>
        isAffineCubeOn (s + 1) A g p_xh.1 p_xh.2).card : ℝ)) :
    let D := fun h : Fin (s + 1) → (EncX p n × EncZ p s n R) =>
      (List.ofFn h).foldr (fun u F w => F w * star (F (w + u))) (encFun s n R A g)
    q ^ n ≤ (((Fintype.card (EncX p n × EncZ p s n R) : ℂ) ^ (s + 2))⁻¹ *
      ∑ v : EncX p n × EncZ p s n R, ∑ h : Fin (s + 1) → (EncX p n × EncZ p s n R), D h v).re := by
  intro D
  let sgn : (Fin (s + 1) → Bool) → ZMod p := fun ω =>
    if (Finset.univ.filter fun a : Fin (s + 1) => ω a = true).card % 2 = 0 then 1 else -1
  let Blk := Fin (s - 1) → (ZMod p × (Fin (s + 1) → ZMod p))
  -- Split `(v, h) : (EncX p n × EncZ p s n R) × (Fin (s + 1) → EncX p n × EncZ p s n R)` into `((x, hx), (y, hy))`.
  let eVH : (EncX p n × EncZ p s n R) × (Fin (s + 1) → EncX p n × EncZ p s n R) ≃
      (EncX p n × (Fin (s + 1) → EncX p n)) × (EncZ p s n R × (Fin (s + 1) → EncZ p s n R)) :=
    { toFun := fun q => ((q.1.1, fun a => (q.2 a).1), (q.1.2, fun a => (q.2 a).2))
      invFun := fun q => ((q.1.1, q.2.1), fun a => (q.1.2 a, q.2.2 a))
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  -- Inner sum over `(y, hy)` for fixed `(x, hx)`.
  let S_inner : (EncX p n × (Fin (s + 1) → EncX p n)) → ℂ := fun xhx =>
    ∑ yhy : EncZ p s n R × (Fin (s + 1) → EncZ p s n R), D (fun a => (xhx.2 a, yhy.2 a)) (xhx.1, yhy.1)
  have hsum_split : ∑ v : EncX p n × EncZ p s n R, ∑ h : Fin (s + 1) → EncX p n × EncZ p s n R, D h v =
      ∑ xhx : EncX p n × (Fin (s + 1) → EncX p n), S_inner xhx := by
    rw [← Fintype.sum_prod_type (fun q : (EncX p n × EncZ p s n R) × (Fin (s + 1) → EncX p n × EncZ p s n R) => D q.2 q.1)]
    rw [← Equiv.sum_comp eVH.symm, Fintype.sum_prod_type]
    rfl
  -- Factor `EncZ p s n R × (Fin (s + 1) → EncZ p s n R)` into `Fin n × Fin R → Blk`.
  let eZ : (EncZ p s n R × (Fin (s + 1) → EncZ p s n R)) ≃ (Fin n × Fin R → Blk) :=
    { toFun := fun yhy ir j => (yhy.1 j ir.1 ir.2, fun a => yhy.2 a j ir.1 ir.2)
      invFun := fun W => (fun j i r => (W (i, r) j).1, fun a j i r => (W (i, r) j).2 a)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  -- Helper: when `isCubeIn (s + 1) A xhx.1 xhx.2`, express `S_inner xhx` as a product of
  -- `(s - 1)`-linear exponential sums over `Blk`.
  have hS_cube : ∀ xhx : EncX p n × (Fin (s + 1) → EncX p n), isCubeIn (s + 1) A xhx.1 xhx.2 →
      S_inner xhx = ∏ ir : Fin n × Fin R,
        ∑ w : Blk, eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
          ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) := by
    intro xhx hcube
    simp only [S_inner]
    have hterm : ∀ yhy : EncZ p s n R × (Fin (s + 1) → EncZ p s n R),
        D (fun a => (xhx.2 a, yhy.2 a)) (xhx.1, yhy.1) =
        ∏ ir : Fin n × Fin R,
          eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
            ∏ j : Fin (s - 1), ((eZ yhy ir j).1 + ∑ a : Fin (s + 1), if ω a then (eZ yhy ir j).2 a else 0)) := by
      intro yhy
      simp only [D]
      rw [foldr_gowers_eq_prod_cube]
      have hpt : ∀ ω : Fin (s + 1) → Bool,
          cubePt (xhx.1, yhy.1) (fun a => (xhx.2 a, yhy.2 a)) ω =
            (cubePt xhx.1 xhx.2 ω, cubePt yhy.1 yhy.2 ω) := by
        intro ω
        refine Prod.ext ?_ ?_
        · simp only [cubePt, Prod.fst_add, Prod.fst_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
        · simp only [cubePt, Prod.snd_add, Prod.snd_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
      have hfac : ∀ ω : Fin (s + 1) → Bool,
          (if (Finset.univ.filter fun a : Fin (s + 1) => ω a = true).card % 2 = 0 then
            encFun s n R A g (cubePt (xhx.1, yhy.1) (fun a => (xhx.2 a, yhy.2 a)) ω)
          else star (encFun s n R A g (cubePt (xhx.1, yhy.1) (fun a => (xhx.2 a, yhy.2 a)) ω))) =
          eChar (sgn ω * ∑ i : Fin n, g (cubePt xhx.1 xhx.2 ω) i * psiPoly p s n R i (cubePt yhy.1 yhy.2 ω)) := by
        intro ω
        rw [hpt ω]
        have hmem : cubePt xhx.1 xhx.2 ω ∈ A := hcube ω
        simp only [encFun, hmem, ↓reduceIte, sgn]
        split_ifs
        · rw [one_mul]
        · rw [← eChar_neg]; congr 1; ring
      simp_rw [hfac, ← eChar_sum]
      congr 1
      have hcoord : ∀ (ω : Fin (s + 1) → Bool) (i : Fin n) (r : Fin R) (j : Fin (s - 1)),
          cubePt yhy.1 yhy.2 ω j i r =
            (eZ yhy (i, r) j).1 + ∑ a : Fin (s + 1), if ω a then (eZ yhy (i, r) j).2 a else 0 := by
        intro ω i r j
        simp only [cubePt, eZ, Equiv.coe_fn_mk, Pi.add_apply, Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
      have hprod_expand : ∑ ω : Fin (s + 1) → Bool,
            sgn ω * ∑ i : Fin n, g (cubePt xhx.1 xhx.2 ω) i * psiPoly p s n R i (cubePt yhy.1 yhy.2 ω) =
          ∑ ir : Fin n × Fin R, ∑ ω : Fin (s + 1) → Bool,
            sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
              ∏ j : Fin (s - 1), ((eZ yhy ir j).1 + ∑ a : Fin (s + 1), if ω a then (eZ yhy ir j).2 a else 0) := by
        rw [Fintype.sum_prod_type]
        calc ∑ ω : Fin (s + 1) → Bool,
              sgn ω * ∑ i : Fin n, g (cubePt xhx.1 xhx.2 ω) i * psiPoly p s n R i (cubePt yhy.1 yhy.2 ω)
            = ∑ ω : Fin (s + 1) → Bool, ∑ i : Fin n, ∑ r : Fin R,
                sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
                  ∏ j : Fin (s - 1), cubePt yhy.1 yhy.2 ω j i r := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [psiPoly, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ i : Fin n, ∑ ω : Fin (s + 1) → Bool, ∑ r : Fin R,
                sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
                  ∏ j : Fin (s - 1), cubePt yhy.1 yhy.2 ω j i r := Finset.sum_comm
          _ = ∑ i : Fin n, ∑ r : Fin R, ∑ ω : Fin (s + 1) → Bool,
                sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
                  ∏ j : Fin (s - 1), ((eZ yhy (i, r) j).1 + ∑ a : Fin (s + 1), if ω a then (eZ yhy (i, r) j).2 a else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => ?_
              congr 1; exact Finset.prod_congr rfl fun j _ => hcoord ω i r j
      exact hprod_expand
    simp_rw [hterm]
    rw [Equiv.sum_comp eZ (fun W : Fin n × Fin R → Blk => ∏ ir : Fin n × Fin R,
      eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
        ∏ j : Fin (s - 1), ((W ir j).1 + ∑ a : Fin (s + 1), if ω a then (W ir j).2 a else 0)))]
    exact (Fintype.prod_sum (fun (ir : Fin n × Fin R) (w : Blk) =>
      eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
        ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)))).symm
  -- (a) For EVERY `xhx`, `0 ≤ (S_inner xhx).re`!
  have hS_nonneg : ∀ xhx : EncX p n × (Fin (s + 1) → EncX p n), 0 ≤ (S_inner xhx).re := by
    intro xhx
    by_cases hcube : isCubeIn (s + 1) A xhx.1 xhx.2
    · rw [hS_cube xhx hcube]
      have hfac_real : ∀ i : Fin n, ∃ c : ℝ, 0 ≤ c ∧
          ∑ w : Blk, eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
            ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) = (c : ℂ) := by
        intro i
        let M : Blk → ZMod p := fun w =>
          ∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
            ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)
        have hlin : ∀ (w : Blk) (j0 : Fin (s - 1)),
            IsLinearMap (ZMod p) (fun v : ZMod p × (Fin (s + 1) → ZMod p) => M (Function.update w j0 v)) := by
          intro w j0
          have hlin_term : ∀ (ω : Fin (s + 1) → Bool),
              IsLinearMap (ZMod p) (fun v : ZMod p × (Fin (s + 1) → ZMod p) =>
                (v.1 + ∑ a : Fin (s + 1), if ω a then v.2 a else 0) *
                  ∏ j ∈ Finset.univ.erase j0, ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) := by
            intro ω
            refine { map_add := fun u v => ?_, map_smul := fun c u => ?_ }
            · have hsum : ∑ a : Fin (s + 1), (if ω a then (u.2 + v.2) a else (0 : ZMod p)) =
                  (∑ a : Fin (s + 1), if ω a then u.2 a else 0) +
                  (∑ a : Fin (s + 1), if ω a then v.2 a else 0) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
              simp only [Prod.fst_add, Prod.snd_add, hsum]; ring
            · have hsum : ∑ a : Fin (s + 1), (if ω a then (c • u.2) a else (0 : ZMod p)) =
                  c * ∑ a : Fin (s + 1), if ω a then u.2 a else 0 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
              simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hsum]; ring
          have hrew : ∀ v : ZMod p × (Fin (s + 1) → ZMod p),
              M (Function.update w j0 v) =
              ∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
                ((v.1 + ∑ a : Fin (s + 1), if ω a then v.2 a else 0) *
                  ∏ j ∈ Finset.univ.erase j0, ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) := by
            intro v
            refine Finset.sum_congr rfl fun ω _ => ?_
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
            simp only [Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          refine {
            map_add := fun u v => by
              simp_rw [hrew, fun ω => (hlin_term ω).map_add u v, mul_add, Finset.sum_add_distrib]
            map_smul := fun c u => by
              simp_rw [hrew, fun ω => (hlin_term ω).map_smul c u, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω _ => by ring }
        have hmb := mbias_eq_ofReal (by omega : 1 ≤ s - 1) (U := fun _ : Fin (s - 1) => ZMod p × (Fin (s + 1) → ZMod p)) M hlin
        have hcard_pos : (0 : ℝ) < (Fintype.card Blk : ℝ) := by
          have : Nonempty Blk := ⟨fun _ => (0, fun _ => 0)⟩; exact_mod_cast Fintype.card_pos
        have hcard_ne : (Fintype.card Blk : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
        refine ⟨(Fintype.card Blk : ℝ) * mbias M, mul_nonneg hcard_pos.le hmb.2.1, ?_⟩
        have h1 := congrArg ((Fintype.card Blk : ℂ) * ·) hmb.1
        rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at h1
        simpa [Complex.ofReal_mul] using h1
      choose c hc_nn hc_eq using hfac_real
      have hprod : ∏ ir : Fin n × Fin R,
          ∑ w : Blk, eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
            ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) =
          ((∏ ir : Fin n × Fin R, c ir.1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun ir _ => hc_eq ir.1
      rw [hprod, Complex.ofReal_re]
      exact Finset.prod_nonneg fun ir _ => hc_nn ir.1
    · -- Not a cube in `A`: every term in `S_inner xhx` is `0`!
      have h0 : S_inner xhx = 0 := by
        refine Finset.sum_eq_zero fun yhy _ => ?_
        simp only [D]
        rw [foldr_gowers_eq_prod_cube]
        simp only [isCubeIn, not_forall] at hcube
        obtain ⟨ω0, hω0⟩ := hcube
        refine Finset.prod_eq_zero (Finset.mem_univ ω0) ?_
        have hfst : (cubePt (xhx.1, yhy.1) (fun a => (xhx.2 a, yhy.2 a)) ω0).1 = cubePt xhx.1 xhx.2 ω0 := by
          simp only [cubePt, Prod.fst_add, Prod.fst_sum]
          congr 1; exact Finset.sum_congr rfl fun a _ => by cases ω0 a <;> simp
        simp only [encFun, hfst, hω0, ↓reduceIte, star_zero, ite_self]
      rw [h0, Complex.zero_re]
  -- (b) For every affine `(s + 1)`-cube `xhx`, `S_inner xhx = (Fintype.card (EncZ p s n R) : ℂ) ^ (s + 2)`!
  have hS_aff : ∀ xhx : EncX p n × (Fin (s + 1) → EncX p n), isAffineCubeOn (s + 1) A g xhx.1 xhx.2 →
      S_inner xhx = ((Fintype.card (EncZ p s n R) : ℂ) ^ (s + 2)) := by
    intro xhx haff
    obtain ⟨hcube, y0, k, hk⟩ := haff
    rw [hS_cube xhx hcube]
    have hzero : ∀ (i : Fin n) (w : Blk),
        ∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) i *
          ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0) = 0 := by
      intro i w
      -- Define degree-`≤ s` polynomial `F : (Fin (s + 1) → ZMod p) → ZMod p`.
      let F : (Fin (s + 1) → ZMod p) → ZMod p := fun t =>
        (y0 i + ∑ a : Fin (s + 1), t a * k a i) *
          ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), t a * (w j).2 a)
      have haff_deg : ∀ (c0 : ZMod p) (c : Fin (s + 1) → ZMod p),
          IsPolyDeg 1 (fun t : Fin (s + 1) → ZMod p => c0 + ∑ a : Fin (s + 1), t a * c a) := by
        intro c0 c
        refine isPolyDeg_add (isPolyDeg_const 1 c0) ?_
        refine isPolyDeg_sum Finset.univ _ fun a _ => ?_
        have hlin : IsPolyDeg 1 (fun t : Fin (s + 1) → ZMod p => c a * t a) :=
          isPolyDeg_smul (c a) (isPolyDeg_linear (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (s + 1) => ZMod p) a))
        simpa [mul_comm] using hlin
      have hprod_deg : ∀ (L : Finset (Fin (s - 1))),
          IsPolyDeg L.card (fun t : Fin (s + 1) → ZMod p =>
            ∏ j ∈ L, ((w j).1 + ∑ a : Fin (s + 1), t a * (w j).2 a)) := by
        intro L
        induction L using Finset.induction_on with
        | empty => simpa using isPolyDeg_const 0 (1 : ZMod p)
        | insert j L hj ih =>
          rw [Finset.card_insert_of_notMem hj]
          have hmul := isPolyDeg_mul (L.card + 1) (by omega) (haff_deg (w j).1 (w j).2) ih
          rw [add_comm 1 L.card] at hmul
          simpa [Finset.prod_insert hj] using hmul
      have hF_deg : IsPolyDeg s F := by
        have h1 := isPolyDeg_mul s (by simp; omega) (haff_deg (y0 i) (fun a => k a i))
          (hprod_deg Finset.univ)
        have hdeg_eq : 1 + (Finset.univ : Finset (Fin (s - 1))).card = s := by simp; omega
        rw [hdeg_eq] at h1
        exact h1
      have hdiff0 : diffFin (s + 1) (fun a : Fin (s + 1) => (Pi.single a (1 : ZMod p) : Fin (s + 1) → ZMod p)) F 0 = 0 :=
        hF_deg _ 0
      rw [diffFin_eq_sum_subsets] at hdiff0
      let eB : Finset (Fin (s + 1)) ≃ (Fin (s + 1) → Bool) :=
        { toFun := fun S a => decide (a ∈ S)
          invFun := fun ω => Finset.univ.filter fun a => ω a = true
          left_inv := fun S => by ext a; simp
          right_inv := fun ω => by ext a; cases h : ω a <;> simp [h] }
      have hmul0 : (-1 : ZMod p) ^ (s + 1) *
          ∑ S : Finset (Fin (s + 1)), (-1 : ZMod p) ^ (s + 1 - S.card) *
            F (0 + ∑ a ∈ S, (Pi.single a (1 : ZMod p) : Fin (s + 1) → ZMod p)) = 0 := by
        rw [hdiff0, mul_zero]
      rw [Finset.mul_sum, ← Equiv.sum_comp eB.symm] at hmul0
      trans (∑ ω : Fin (s + 1) → Bool, (-1 : ZMod p) ^ (s + 1) *
        ((-1 : ZMod p) ^ (s + 1 - (eB.symm ω).card) *
          F (0 + ∑ a ∈ eB.symm ω, (Pi.single a (1 : ZMod p) : Fin (s + 1) → ZMod p))))
      swap
      · exact hmul0
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hsign : sgn ω = (-1 : ZMod p) ^ (s + 1) * (-1 : ZMod p) ^ (s + 1 - (eB.symm ω).card) := by
        have hle : (eB.symm ω).card ≤ s + 1 := by simpa using Finset.card_le_univ (eB.symm ω)
        have h1 : (-1 : ZMod p) ^ (s + 1) * (-1 : ZMod p) ^ (s + 1 - (eB.symm ω).card) =
            (-1 : ZMod p) ^ (eB.symm ω).card := by
          have hexp : s + 1 + (s + 1 - (eB.symm ω).card) + (eB.symm ω).card = 2 * (s + 1) := by omega
          have h2 : (-1 : ZMod p) ^ (s + 1 + (s + 1 - (eB.symm ω).card)) * (-1 : ZMod p) ^ (eB.symm ω).card = 1 := by
            rw [← pow_add, hexp, pow_mul]; norm_num
          have hsq : (-1 : ZMod p) ^ (eB.symm ω).card * (-1 : ZMod p) ^ (eB.symm ω).card = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [← pow_add]
          calc (-1 : ZMod p) ^ (s + 1 + (s + 1 - (eB.symm ω).card))
              = (-1 : ZMod p) ^ (s + 1 + (s + 1 - (eB.symm ω).card)) *
                  ((-1 : ZMod p) ^ (eB.symm ω).card * (-1 : ZMod p) ^ (eB.symm ω).card) := by rw [hsq, mul_one]
            _ = ((-1 : ZMod p) ^ (s + 1 + (s + 1 - (eB.symm ω).card)) * (-1 : ZMod p) ^ (eB.symm ω).card) *
                  (-1 : ZMod p) ^ (eB.symm ω).card := by ring
            _ = (-1 : ZMod p) ^ (eB.symm ω).card := by rw [h2, one_mul]
        rw [h1]
        simp only [sgn, eB, Equiv.coe_fn_symm_mk]
        rcases Nat.even_or_odd (Finset.univ.filter fun a : Fin (s + 1) => ω a = true).card with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm]
          have hpar : (m + m) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte]
          rw [← two_mul, pow_mul]; norm_num
        · rw [hm]
          have hpar : ¬ (2 * m + 1) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte]
          rw [pow_succ, pow_mul]; norm_num
      have harg : ∀ a : Fin (s + 1),
          (0 + ∑ b ∈ eB.symm ω, (Pi.single b (1 : ZMod p) : Fin (s + 1) → ZMod p)) a =
            if ω a then 1 else 0 := by
        intro a
        rw [zero_add, Finset.sum_apply]
        by_cases ha : ω a = true
        · have hmem : a ∈ eB.symm ω := by simp [eB, ha]
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro b _ hb; simp [Pi.single_eq_of_ne hb.symm]
          · intro h; exact absurd hmem h
        · have hnot : a ∉ eB.symm ω := by simp [eB, ha]
          rw [Finset.sum_eq_zero]
          · simp [ha]
          · intro b hb
            have hne : a ≠ b := fun h => hnot (h ▸ hb)
            simp [Pi.single_eq_of_ne hne]
      have hF_val : F (0 + ∑ b ∈ eB.symm ω, (Pi.single b (1 : ZMod p) : Fin (s + 1) → ZMod p)) =
          g (cubePt xhx.1 xhx.2 ω) i *
            ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0) := by
        simp only [F, harg]
        rw [hk ω]
        congr 1
        · simp only [cubePt, Pi.add_apply, Finset.sum_apply]
          congr 1; refine Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; refine Finset.sum_congr rfl fun a _ => by cases ω a <;> simp
      rw [hsign, hF_val]; ring
    have hprod1 : ∏ ir : Fin n × Fin R,
        ∑ w : Blk, eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
          ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) =
        ((Fintype.card Blk : ℂ) ^ (Fintype.card (Fin n × Fin R))) := by
      have hterm1 : ∀ ir : Fin n × Fin R,
          ∑ w : Blk, eChar (∑ ω : Fin (s + 1) → Bool, sgn ω * g (cubePt xhx.1 xhx.2 ω) ir.1 *
            ∏ j : Fin (s - 1), ((w j).1 + ∑ a : Fin (s + 1), if ω a then (w j).2 a else 0)) =
          (Fintype.card Blk : ℂ) := fun ir => by
        simp [hzero ir.1]
      simp_rw [hterm1, Finset.prod_const, Finset.card_univ]
    rw [hprod1]
    have hcard_eq : Fintype.card Blk ^ Fintype.card (Fin n × Fin R) = Fintype.card (EncZ p s n R) ^ (s + 2) := by
      have h1 : Fintype.card (EncZ p s n R × (Fin (s + 1) → EncZ p s n R)) = Fintype.card (Fin n × Fin R → Blk) :=
        Fintype.card_congr eZ
      have h2 : Fintype.card (EncZ p s n R) * Fintype.card (EncZ p s n R) ^ (s + 1) = Fintype.card (EncZ p s n R) ^ (s + 2) := by
        rw [← pow_succ']
      rw [← h2]
      simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h1.symm
    exact_mod_cast hcard_eq
  -- Combine: drop non-affine-cube terms (`≥ 0`), keep affine cubes (`= |EncZ|^(s + 2)`).
  rw [hsum_split]
  have hre_mul : (((Fintype.card (EncX p n × EncZ p s n R) : ℂ) ^ (s + 2))⁻¹ *
      ∑ xhx : EncX p n × (Fin (s + 1) → EncX p n), S_inner xhx).re =
      ((Fintype.card (EncX p n × EncZ p s n R) : ℝ) ^ (s + 2))⁻¹ *
        ∑ xhx : EncX p n × (Fin (s + 1) → EncX p n), (S_inner xhx).re := by
    have hcast : ((Fintype.card (EncX p n × EncZ p s n R) : ℂ) ^ (s + 2))⁻¹ =
        ((((Fintype.card (EncX p n × EncZ p s n R) : ℝ) ^ (s + 2))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre_mul]
  let Caff := Finset.univ.filter fun xhx : EncX p n × (Fin (s + 1) → EncX p n) =>
    isAffineCubeOn (s + 1) A g xhx.1 xhx.2
  have hsum_ge : (Caff.card : ℝ) * (Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2) ≤
      ∑ xhx : EncX p n × (Fin (s + 1) → EncX p n), (S_inner xhx).re := by
    calc (Caff.card : ℝ) * (Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2)
        = ∑ _xhx ∈ Caff, (Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2) := by simp
      _ = ∑ xhx ∈ Caff, (S_inner xhx).re := by
          refine Finset.sum_congr rfl fun xhx hx => ?_
          rw [hS_aff xhx (Finset.mem_filter.mp hx).2]
          have : ((Fintype.card (EncZ p s n R) : ℂ) ^ (s + 2)) = (((Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [this, Complex.ofReal_re]
      _ ≤ ∑ xhx : EncX p n × (Fin (s + 1) → EncX p n), (S_inner xhx).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Caff) (fun xhx _ _ => hS_nonneg xhx)
  have hcardV : (Fintype.card (EncX p n × EncZ p s n R) : ℝ) = (p : ℝ) ^ n * (Fintype.card (EncZ p s n R) : ℝ) := by
    have h1 : Fintype.card (EncX p n × EncZ p s n R) = p ^ n * Fintype.card (EncZ p s n R) := by
      simp [EncX, Fintype.card_prod, ZMod.card]
    exact_mod_cast h1
  have hZ_pos : (0 : ℝ) < (Fintype.card (EncZ p s n R) : ℝ) := by
    have : Nonempty (EncZ p s n R) := ⟨fun _ _ _ => 0⟩; exact_mod_cast Fintype.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hV_pos : (0 : ℝ) < (Fintype.card (EncX p n × EncZ p s n R) : ℝ) ^ (s + 2) := by rw [hcardV]; positivity
  rw [le_inv_mul_iff₀ hV_pos, hcardV, mul_pow]
  calc (((p : ℝ) ^ n) ^ (s + 2) * (Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2)) * q ^ n
      = (q ^ n * ((p : ℝ) ^ n) ^ (s + 2)) * (Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2) := by ring
    _ ≤ (Caff.card : ℝ) * (Fintype.card (EncZ p s n R) : ℝ) ^ (s + 2) :=
        mul_le_mul_of_nonneg_right hcubes (by positivity)
    _ ≤ ∑ xhx : EncX p n × (Fin (s + 1) → EncX p n), (S_inner xhx).re := hsum_ge

/-! ### Part 2: Exact correlation bound for `s = 2` (`R = 1`) -/

/-- Exact expansion of `‖|Z|⁻¹ ∑_y eChar(F y)‖²` via first differences `diff1 u F y`. -/
private lemma norm_sq_avg_eChar_eq_diff1 {p : ℕ} [Fact p.Prime] {Z : Type*}
    [AddCommGroup Z] [Fintype Z] (F : Z → ZMod p) :
    ((‖(Fintype.card Z : ℂ)⁻¹ * ∑ y : Z, eChar (F y)‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card Z : ℂ)⁻¹ * (Fintype.card Z : ℂ)⁻¹ *
        ∑ u : Z, ∑ y : Z, eChar (diff1 u F y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  have hmul : (∑ y2 : Z, eChar (F y2)) * ∑ y1 : Z, (starRingEnd ℂ) (eChar (F y1)) =
      ∑ y1 : Z, ∑ y2 : Z, eChar (F y2 - F y1) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
    rw [eChar_sub, Complex.star_def]
  have h1 : ((Fintype.card Z : ℂ)⁻¹ * ∑ y2 : Z, eChar (F y2)) *
      ((Fintype.card Z : ℂ)⁻¹ * ∑ y1 : Z, (starRingEnd ℂ) (eChar (F y1))) =
      (Fintype.card Z : ℂ)⁻¹ * (Fintype.card Z : ℂ)⁻¹ *
        ∑ y1 : Z, ∑ y2 : Z, eChar (F y2 - F y1) := by
    rw [← hmul]; ring
  have hch : ∑ y1 : Z, ∑ y2 : Z, eChar (F y2 - F y1) =
      ∑ u : Z, ∑ y : Z, eChar (diff1 u F y) := by
    have hch1 : ∀ y1 : Z, ∑ y2 : Z, eChar (F y2 - F y1) = ∑ u : Z, eChar (diff1 u F y1) := by
      intro y1
      exact (Equiv.sum_comp (Equiv.addLeft y1) (fun y2 => eChar (F y2 - F y1))).symm
    simp_rw [hch1]
    exact Finset.sum_comm
  exact h1.trans (congrArg _ hch)

/-- Exact evaluation of `‖J x‖^2` for a degree-`≤ 2` phase `ψ` on `EncX p n × EncZ p 2 n 1`. -/
private lemma encFun_corr_s2_J_sq {p n : ℕ} [Fact p.Prime]
    (g : EncX p n → EncX p n)
    (ψ : EncX p n × EncZ p 2 n 1 → ZMod p)
    (B_ZZ : EncZ p 2 n 1 → EncZ p 2 n 1 → ZMod p)
    (B_XZ : EncX p n → EncZ p 2 n 1 → ZMod p)
    (b : EncZ p 2 n 1 → ZMod p)
    (hBZZ_lin_y : ∀ u : EncZ p 2 n 1, IsLinearMap (ZMod p) (fun y : EncZ p 2 n 1 => B_ZZ y u))
    (hdiff_ψ : ∀ (x : EncX p n) (y u : EncZ p 2 n 1),
      diff1 ((0 : EncX p n), u) ψ (x, y) = b u + B_XZ x u + B_ZZ y u)
    (K : Submodule (ZMod p) (EncZ p 2 n 1))
    (hmem_K : ∀ u : EncZ p 2 n 1, u ∈ K ↔ ∀ y : EncZ p 2 n 1, B_ZZ y u = 0)
    (Tlin : (EncX p n × EncX p n) →ₗ[ZMod p] (K →ₗ[ZMod p] ZMod p))
    (hTlin : ∀ (xz : EncX p n × EncX p n) (u : K),
      Tlin xz u = (∑ i : Fin n, xz.2 i * u.1 0 i 0) - B_XZ xz.1 u.1)
    (bLin : K →ₗ[ZMod p] ZMod p)
    (hbLin : ∀ u : K, bLin u = b u.1)
    (x : EncX p n) :
    ‖(Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ *
      ∑ y : EncZ p 2 n 1, eChar ((∑ i : Fin n, g x i * psiPoly p 2 n 1 i y) - ψ (x, y))‖ ^ 2 =
    if Tlin (x, g x) = bLin then
      (Fintype.card K : ℝ) / (Fintype.card (EncZ p 2 n 1) : ℝ)
    else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hZ_card : Fintype.card (EncZ p 2 n 1) = p ^ n := by simp [EncZ, ZMod.card]
  have hZ_pos : (0 : ℝ) < (Fintype.card (EncZ p 2 n 1) : ℝ) := by
    rw [hZ_card, Nat.cast_pow]; positivity
  have hZ_ne : (Fintype.card (EncZ p 2 n 1) : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
  let F : EncZ p 2 n 1 → ZMod p := fun y => (∑ i : Fin n, g x i * psiPoly p 2 n 1 i y) - ψ (x, y)
  have hsq_c : ((‖(Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ * ∑ y : EncZ p 2 n 1, eChar (F y)‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ * (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ *
        ∑ u : EncZ p 2 n 1, ∑ y : EncZ p 2 n 1, eChar (diff1 u F y) :=
    norm_sq_avg_eChar_eq_diff1 F
  have hdiff_F : ∀ y u : EncZ p 2 n 1,
      diff1 u F y = ((∑ i : Fin n, g x i * u 0 i 0) - B_XZ x u - b u) + (-B_ZZ y u) := by
    intro y u
    have h1 : diff1 u (fun w : EncZ p 2 n 1 => ∑ i : Fin n, g x i * psiPoly p 2 n 1 i w) y =
        ∑ i : Fin n, g x i * u 0 i 0 := by
      simp only [diff1, psiPoly, Fin.sum_univ_one, Pi.add_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp1 : ∏ j : Fin (2 - 1), (y j i 0 + u j i 0) = y 0 i 0 + u 0 i 0 :=
        Fin.prod_univ_one (fun j : Fin 1 => y j i 0 + u j i 0)
      have hp2 : ∏ j : Fin (2 - 1), y j i 0 = y 0 i 0 :=
        Fin.prod_univ_one (fun j : Fin 1 => y j i 0)
      rw [hp1, hp2]; ring
    have h2 : diff1 u (fun w : EncZ p 2 n 1 => ψ (x, w)) y = b u + B_XZ x u + B_ZZ y u := by
      have := hdiff_ψ x y u
      simpa [diff1] using this
    have h3 : diff1 u F y = diff1 u (fun w : EncZ p 2 n 1 => ∑ i : Fin n, g x i * psiPoly p 2 n 1 i w) y -
        diff1 u (fun w : EncZ p 2 n 1 => ψ (x, w)) y := by
      simp only [F, diff1]; ring
    rw [h3, h1, h2]; ring
  have hinner : ∀ u : EncZ p 2 n 1,
      ∑ y : EncZ p 2 n 1, eChar (diff1 u F y) =
      if u ∈ K then (Fintype.card (EncZ p 2 n 1) : ℂ) * eChar ((∑ i : Fin n, g x i * u 0 i 0) - B_XZ x u - b u) else 0 := by
    intro u
    simp_rw [hdiff_F _ u, eChar_add, ← Finset.mul_sum]
    let L_u : EncZ p 2 n 1 →ₗ[ZMod p] ZMod p :=
      { toFun := fun y => -B_ZZ y u
        map_add' := fun y1 y2 => by rw [(hBZZ_lin_y u).map_add y1 y2]; ring
        map_smul' := fun c y1 => by rw [(hBZZ_lin_y u).map_smul c y1]; simp [smul_eq_mul] }
    have hL : ∑ y : EncZ p 2 n 1, eChar (-B_ZZ y u) = ∑ y : EncZ p 2 n 1, eChar (L_u y) := rfl
    rw [hL, sum_eChar_linear L_u]
    have hiff : L_u = 0 ↔ u ∈ K := by
      rw [hmem_K u]
      constructor
      · intro h0 y
        have := congrFun (congrArg DFunLike.coe h0) y
        simpa [L_u] using this
      · intro hu
        exact LinearMap.ext fun y => by simp [L_u, hu y]
    by_cases hu : u ∈ K
    · simp only [iff_true_intro (hiff.mpr hu), iff_true_intro hu, ↓reduceIte, mul_comm]
    · simp only [iff_false_intro (mt hiff.mp hu), iff_false_intro hu, ↓reduceIte, mul_zero]
  simp_rw [hinner] at hsq_c
  have hsum_K : ∑ u : EncZ p 2 n 1, (if u ∈ K then
        (Fintype.card (EncZ p 2 n 1) : ℂ) * eChar ((∑ i : Fin n, g x i * u 0 i 0) - B_XZ x u - b u) else 0) =
      (Fintype.card (EncZ p 2 n 1) : ℂ) * ∑ u : K, eChar ((Tlin (x, g x) - bLin) u) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun u : EncZ p 2 n 1 => if h : u ∈ K then (⟨u, h⟩ : K) else 0) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u1 hu1 u2 hu2 heq
      have h1 : u1 ∈ K := (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2
      have h2 : u2 ∈ K := (Finset.mem_filter.mp (Finset.mem_coe.mp hu2)).2
      simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
      exact heq
    · intro u _
      refine ⟨u.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩), ?_⟩
      simp [u.2]
    · intro u hu
      have h1 : u ∈ K := (Finset.mem_filter.mp hu).2
      have hite : (if h : u ∈ K then (⟨u, h⟩ : K) else 0) = ⟨u, h1⟩ := by split_ifs; rfl
      rw [hite, LinearMap.sub_apply, hTlin (x, g x) ⟨u, h1⟩, hbLin ⟨u, h1⟩]
  rw [hsum_K, sum_eChar_linear (Tlin (x, g x) - bLin)] at hsq_c
  have hre := congrArg Complex.re hsq_c
  rw [Complex.ofReal_re] at hre
  change ‖(Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ * ∑ y : EncZ p 2 n 1, eChar (F y)‖ ^ 2 = _
  rw [hre]
  by_cases heq : Tlin (x, g x) = bLin
  · have hsub0 : Tlin (x, g x) - bLin = 0 := sub_eq_zero.mpr heq
    simp only [iff_true_intro hsub0, iff_true_intro heq, ↓reduceIte]
    have hsimp : (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ * (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ *
        ((Fintype.card (EncZ p 2 n 1) : ℂ) * (Fintype.card K : ℂ)) =
        (((Fintype.card K : ℝ) / (Fintype.card (EncZ p 2 n 1) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      field_simp [hZ_ne]
    rw [hsimp, Complex.ofReal_re]
  · have hsub0 : Tlin (x, g x) - bLin ≠ 0 := sub_ne_zero.mpr heq
    simp only [iff_false_intro hsub0, iff_false_intro heq, ↓reduceIte, mul_zero, Complex.zero_re]

/-- For `s = 2` (`R = 1`), any degree-`≤ 2` phase `ψ` on `EncX p n × EncZ p 2 n 1` correlates with
`encFun 2 n 1 A g` by at most `(4 / √p)^n` whenever `(A, g)` satisfies the affine-subspace
intersection bound. -/
theorem encFun_corr_s2 {p n : ℕ} [Fact p.Prime] (_hn : 1 ≤ n)
    (A : Finset (EncX p n)) (g : EncX p n → EncX p n)
    (hinter : ∀ (m : ℕ), m ≤ n →
      ∀ (v0 : EncX p n × EncX p n)
        (W : Submodule (ZMod p) (EncX p n × EncX p n)),
        Module.finrank (ZMod p) W ≤ n + m →
        ((A.filter fun x => (x, g x) - v0 ∈ W).card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m))
    (ψ : EncX p n × EncZ p 2 n 1 → ZMod p)
    (hψ : IsPolyDeg 2 ψ) :
    ‖((Fintype.card (EncX p n × EncZ p 2 n 1) : ℂ))⁻¹ *
      ∑ xy : EncX p n × EncZ p 2 n 1, encFun 2 n 1 A g xy * eChar (-(ψ xy))‖ ≤
      (4 / Real.sqrt (p : ℝ)) ^ n := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hX_card : Fintype.card (EncX p n) = p ^ n := by simp [EncX, ZMod.card]
  have hZ_card : Fintype.card (EncZ p 2 n 1) = p ^ n := by simp [EncZ, ZMod.card]
  have hZ_pos : (0 : ℝ) < (Fintype.card (EncZ p 2 n 1) : ℝ) := by rw [hZ_card, Nat.cast_pow]; positivity
  have hX_pos : (0 : ℝ) < (Fintype.card (EncX p n) : ℝ) := by rw [hX_card, Nat.cast_pow]; positivity
  -- Write `I = |EncX|⁻¹ * ∑_{x ∈ A} J x`.
  let J : EncX p n → ℂ := fun x => (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ *
    ∑ y : EncZ p 2 n 1, eChar ((∑ i : Fin n, g x i * psiPoly p 2 n 1 i y) - ψ (x, y))
  have hI_eq : ((Fintype.card (EncX p n × EncZ p 2 n 1) : ℂ))⁻¹ *
        ∑ xy : EncX p n × EncZ p 2 n 1, encFun 2 n 1 A g xy * eChar (-(ψ xy)) =
      (Fintype.card (EncX p n) : ℂ)⁻¹ * ∑ x ∈ A, J x := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
    rw [mul_assoc]; congr 1
    rw [Finset.mul_sum]
    have hsplit : ∑ x : EncX p n, (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ *
          ∑ y : EncZ p 2 n 1, encFun 2 n 1 A g (x, y) * eChar (-(ψ (x, y))) =
        ∑ x ∈ A, (Fintype.card (EncZ p 2 n 1) : ℂ)⁻¹ *
          ∑ y : EncZ p 2 n 1, encFun 2 n 1 A g (x, y) * eChar (-(ψ (x, y))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
      simp [encFun, hx]
    rw [hsplit]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [encFun, hx, ↓reduceIte, ← eChar_add, sub_eq_add_neg]
  rw [hI_eq]
  -- Extract the bilinear forms `B_ZZ`, `B_XZ` and affine part `b` of `ψ`.
  let B_ZZ : EncZ p 2 n 1 → EncZ p 2 n 1 → ZMod p :=
    fun y u => polyPolar 2 ψ ![((0 : EncX p n), y), ((0 : EncX p n), u)]
  let B_XZ : EncX p n → EncZ p 2 n 1 → ZMod p :=
    fun x u => polyPolar 2 ψ ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)]
  let b : EncZ p 2 n 1 → ZMod p := fun u => diff1 ((0 : EncX p n), u) ψ (0, 0)
  have hBZZ_lin_y : ∀ u : EncZ p 2 n 1, IsLinearMap (ZMod p) (fun y : EncZ p 2 n 1 => B_ZZ y u) := fun u =>
    { map_add := fun y1 y2 => by
        have h := polyPolar_add_coord hψ ![((0 : EncX p n), y1), ((0 : EncX p n), u)] 0 (0, y1) (0, y2)
        have h1 : ∀ w : EncZ p 2 n 1, Function.update ![((0 : EncX p n), y1), ((0 : EncX p n), u)] 0 ((0 : EncX p n), w) =
            ![((0 : EncX p n), w), ((0 : EncX p n), u)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_ZZ, h1] using h
      map_smul := fun c y1 => by
        have h := polyPolar_smul_coord hψ ![((0 : EncX p n), y1), ((0 : EncX p n), u)] 0 c (0, y1)
        have h1 : ∀ w : EncZ p 2 n 1, Function.update ![((0 : EncX p n), y1), ((0 : EncX p n), u)] 0 ((0 : EncX p n), w) =
            ![((0 : EncX p n), w), ((0 : EncX p n), u)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_ZZ, h1] using h }
  have hBZZ_lin_u : ∀ y : EncZ p 2 n 1, IsLinearMap (ZMod p) (fun u : EncZ p 2 n 1 => B_ZZ y u) := fun y =>
    { map_add := fun u1 u2 => by
        have h := polyPolar_add_coord hψ ![((0 : EncX p n), y), ((0 : EncX p n), u1)] 1 (0, u1) (0, u2)
        have h1 : ∀ w : EncZ p 2 n 1, Function.update ![((0 : EncX p n), y), ((0 : EncX p n), u1)] 1 ((0 : EncX p n), w) =
            ![((0 : EncX p n), y), ((0 : EncX p n), w)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_ZZ, h1] using h
      map_smul := fun c u1 => by
        have h := polyPolar_smul_coord hψ ![((0 : EncX p n), y), ((0 : EncX p n), u1)] 1 c (0, u1)
        have h1 : ∀ w : EncZ p 2 n 1, Function.update ![((0 : EncX p n), y), ((0 : EncX p n), u1)] 1 ((0 : EncX p n), w) =
            ![((0 : EncX p n), y), ((0 : EncX p n), w)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_ZZ, h1] using h }
  have hBXZ_lin_x : ∀ u : EncZ p 2 n 1, IsLinearMap (ZMod p) (fun x : EncX p n => B_XZ x u) := fun u =>
    { map_add := fun x1 x2 => by
        have h := polyPolar_add_coord hψ ![(x1, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] 0 (x1, 0) (x2, 0)
        have h1 : ∀ w : EncX p n, Function.update ![(x1, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] 0 (w, (0 : EncZ p 2 n 1)) =
            ![(w, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_XZ, h1] using h
      map_smul := fun c x1 => by
        have h := polyPolar_smul_coord hψ ![(x1, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] 0 c (x1, 0)
        have h1 : ∀ w : EncX p n, Function.update ![(x1, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] 0 (w, (0 : EncZ p 2 n 1)) =
            ![(w, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_XZ, h1] using h }
  have hBXZ_lin_u : ∀ x : EncX p n, IsLinearMap (ZMod p) (fun u : EncZ p 2 n 1 => B_XZ x u) := fun x =>
    { map_add := fun u1 u2 => by
        have h := polyPolar_add_coord hψ ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u1)] 1 (0, u1) (0, u2)
        have h1 : ∀ w : EncZ p 2 n 1, Function.update ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u1)] 1 ((0 : EncX p n), w) =
            ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), w)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_XZ, h1] using h
      map_smul := fun c u1 => by
        have h := polyPolar_smul_coord hψ ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u1)] 1 c (0, u1)
        have h1 : ∀ w : EncZ p 2 n 1, Function.update ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u1)] 1 ((0 : EncX p n), w) =
            ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), w)] := by
          intro w; ext a <;> fin_cases a <;> simp
        simpa [B_XZ, h1] using h }
  have hdiff_ψ : ∀ (x : EncX p n) (y u : EncZ p 2 n 1),
      diff1 ((0 : EncX p n), u) ψ (x, y) = b u + B_XZ x u + B_ZZ y u := by
    intro x y u
    have h1 : diff1 (x, (0 : EncZ p 2 n 1)) (diff1 ((0 : EncX p n), u) ψ) (0, 0) = B_XZ x u := by
      have := diffFin_eq_polyPolar hψ ![(x, (0 : EncZ p 2 n 1)), ((0 : EncX p n), u)] (0, 0)
      simpa [B_XZ, diffFin] using this
    have h2 : diff1 ((0 : EncX p n), y) (diff1 ((0 : EncX p n), u) ψ) (x, 0) = B_ZZ y u := by
      have := diffFin_eq_polyPolar hψ ![((0 : EncX p n), y), ((0 : EncX p n), u)] (x, 0)
      simpa [B_ZZ, diffFin] using this
    simp only [diff1, Prod.mk_add_mk, zero_add, add_zero] at h1 h2
    simp only [b, diff1, Prod.mk_add_mk, zero_add, add_zero]
    rw [← h1, ← h2]; ring
  -- Define kernel subspace `K := {u | ∀ y, B_ZZ y u = 0}` as `LinearMap.ker`.
  let BZZ_lin : EncZ p 2 n 1 →ₗ[ZMod p] (EncZ p 2 n 1 →ₗ[ZMod p] ZMod p) :=
    { toFun := fun u => (hBZZ_lin_y u).mk'
      map_add' := fun u1 u2 => LinearMap.ext fun y => (hBZZ_lin_u y).map_add u1 u2
      map_smul' := fun c u => LinearMap.ext fun y => (hBZZ_lin_u y).map_smul c u }
  let K : Submodule (ZMod p) (EncZ p 2 n 1) := LinearMap.ker BZZ_lin
  have hmem_K : ∀ u : EncZ p 2 n 1, u ∈ K ↔ ∀ y : EncZ p 2 n 1, B_ZZ y u = 0 := by
    intro u
    simp only [K, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, BZZ_lin,
      LinearMap.coe_mk, AddHom.coe_mk, IsLinearMap.mk'_apply]
  have hb_K_add : ∀ u1 u2 : K, b (u1.1 + u2.1) = b u1.1 + b u2.1 := by
    intro u1 u2
    have h1 := hdiff_ψ 0 u1.1 u2.1
    rw [(hmem_K u2.1).mp u2.2 u1.1, add_zero] at h1
    have hB0 : B_XZ 0 u2.1 = 0 := (hBXZ_lin_x u2.1).map_zero
    rw [hB0, add_zero] at h1
    simp only [b, diff1, Prod.mk_add_mk, zero_add] at h1 ⊢
    have h2 : ψ (0, u1.1 + u2.1) - ψ (0, u1.1) = ψ (0, u2.1) - ψ (0, 0) := h1
    linear_combination h2
  have hb_K_lin : IsLinearMap (ZMod p) (fun u : K => b u.1) := by
    have hnat : ∀ (k : ℕ) (u : K), b ((k : ZMod p) • u.1) = (k : ZMod p) * b u.1 := by
      intro k u
      induction k with
      | zero => simp [b, diff1]
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        have hadd := hb_K_add ⟨(k : ZMod p) • u.1, K.smul_mem _ u.2⟩ u
        rw [hadd, ih]; ring
    exact {
      map_add := fun u1 u2 => hb_K_add u1 u2
      map_smul := fun c u => by
        have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
        conv_lhs => rw [hc]
        conv_rhs => rw [hc]
        simpa [smul_eq_mul] using hnat c.val u }
  -- Define linear map `Tlin : (EncX × EncX) →ₗ[ZMod p] (K →ₗ[ZMod p] ZMod p)` and `W := ker Tlin`.
  let Tlin : (EncX p n × EncX p n) →ₗ[ZMod p] (K →ₗ[ZMod p] ZMod p) :=
    { toFun := fun xz =>
        { toFun := fun u => (∑ i : Fin n, xz.2 i * u.1 0 i 0) - B_XZ xz.1 u.1
          map_add' := fun u1 u2 => by
            have hsum : ∑ i : Fin n, xz.2 i * (u1 + u2).1 0 i 0 =
                (∑ i : Fin n, xz.2 i * u1.1 0 i 0) + (∑ i : Fin n, xz.2 i * u2.1 0 i 0) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by
                change xz.2 i * (u1.1 0 i 0 + u2.1 0 i 0) = _; ring
            have hB : B_XZ xz.1 (u1 + u2).1 = B_XZ xz.1 u1.1 + B_XZ xz.1 u2.1 :=
              (hBXZ_lin_u xz.1).map_add u1.1 u2.1
            rw [hsum, hB]; ring
          map_smul' := fun c u => by
            have hsum : ∑ i : Fin n, xz.2 i * (c • u).1 0 i 0 =
                c * ∑ i : Fin n, xz.2 i * u.1 0 i 0 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by
                change xz.2 i * (c * u.1 0 i 0) = _; ring
            have hB : B_XZ xz.1 (c • u).1 = c * B_XZ xz.1 u.1 :=
              (hBXZ_lin_u xz.1).map_smul c u.1
            simp only [RingHom.id_apply, smul_eq_mul, hsum, hB]; ring }
      map_add' := fun p1 p2 => LinearMap.ext fun u => by
        have hsum : ∑ i : Fin n, (p1 + p2).2 i * u.1 0 i 0 =
            (∑ i : Fin n, p1.2 i * u.1 0 i 0) + (∑ i : Fin n, p2.2 i * u.1 0 i 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            change (p1.2 i + p2.2 i) * u.1 0 i 0 = _; ring
        have hB : B_XZ (p1 + p2).1 u.1 = B_XZ p1.1 u.1 + B_XZ p2.1 u.1 :=
          (hBXZ_lin_x u.1).map_add p1.1 p2.1
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hsum, hB]; ring
      map_smul' := fun c p1 => LinearMap.ext fun u => by
        have hsum : ∑ i : Fin n, (c • p1).2 i * u.1 0 i 0 =
            c * ∑ i : Fin n, p1.2 i * u.1 0 i 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            change (c * p1.2 i) * u.1 0 i 0 = _; ring
        have hB : B_XZ (c • p1).1 u.1 = c * B_XZ p1.1 u.1 :=
          (hBXZ_lin_x u.1).map_smul c p1.1
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, hsum, hB]; ring }
  let bLin : K →ₗ[ZMod p] ZMod p := hb_K_lin.mk'
  -- Exact evaluation of `‖J x‖ ^ 2`.
  have hJ_sq : ∀ x : EncX p n,
      ‖J x‖ ^ 2 = if Tlin (x, g x) = bLin then (Fintype.card K : ℝ) / (Fintype.card (EncZ p 2 n 1) : ℝ) else 0 :=
    fun x => encFun_corr_s2_J_sq g ψ B_ZZ B_XZ b hBZZ_lin_y hdiff_ψ K hmem_K Tlin
      (fun _ _ => rfl) bLin (fun _ => rfl) x
  -- `Tlin` is surjective onto `K →ₗ ZMod p`, so `finrank (ker Tlin) = 2 * n - finrank K`.
  have hT_surj : Function.Surjective Tlin := by
    intro φ
    obtain ⟨K', hK'⟩ := Submodule.exists_isCompl K
    let eK : (K × K') ≃ₗ[ZMod p] EncZ p 2 n 1 := Submodule.prodEquivOfIsCompl K K' hK'
    let φZ : EncZ p 2 n 1 →ₗ[ZMod p] ZMod p := φ.comp ((LinearMap.fst (ZMod p) K K').comp eK.symm.toLinearMap)
    have hφZ : ∀ u : K, φZ u.1 = φ u := by
      intro u
      have h1 : eK.symm u.1 = (u, 0) := by
        apply eK.injective; rw [eK.apply_symm_apply]
        change u.1 = K.subtype u + K'.subtype 0
        simp
      simp [φZ, h1]
    let z : EncX p n := fun i => φZ (fun _ j _ => if j = i then 1 else 0)
    refine ⟨(0, z), LinearMap.ext fun u => ?_⟩
    have hB0 : B_XZ 0 u.1 = 0 := (hBXZ_lin_x u.1).map_zero
    simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, hB0, sub_zero, z]
    have hu_exp : u.1 = ∑ i : Fin n, u.1 0 i 0 • (fun (_ : Fin 1) (j : Fin n) (_ : Fin 1) => if j = i then (1 : ZMod p) else 0) := by
      ext a j b
      rw [Fin.eq_zero a, Fin.eq_zero b]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hφZ u]
    conv_rhs => rw [hu_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let W : Submodule (ZMod p) (EncX p n × EncX p n) := LinearMap.ker Tlin
  let r : ℕ := Module.finrank (ZMod p) K
  have hr_le : r ≤ n := by
    have h1 := Submodule.finrank_le K
    have hdimZ : Module.finrank (ZMod p) (EncZ p 2 n 1) = n := by
      simp [EncZ, Module.finrank_pi_fintype]
    omega
  let m : ℕ := n - r
  have hm_le : m ≤ n := Nat.sub_le n r
  have hW_dim : Module.finrank (ZMod p) W ≤ n + m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Tlin
    have hrange : Module.finrank (ZMod p) (LinearMap.range Tlin) = r := by
      rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top]
      exact Subspace.dual_finrank_eq
    have hdimXX : Module.finrank (ZMod p) (EncX p n × EncX p n) = 2 * n := by
      rw [Module.finrank_prod]
      have hdimX : Module.finrank (ZMod p) (EncX p n) = n := by simp [EncX]
      omega
    rw [hrange, hdimXX] at hrn
    change Module.finrank (ZMod p) (LinearMap.ker Tlin) ≤ n + m
    omega
  have hcardK : (Fintype.card K : ℝ) / (Fintype.card (EncZ p 2 n 1) : ℝ) = ((Real.sqrt (p : ℝ))⁻¹ ^ m) ^ 2 := by
    have hK_pow : Fintype.card K = p ^ r := by
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
      simpa [ZMod.card, r] using this
    rw [hK_pow, hZ_card, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm m 2, pow_mul,
      inv_pow, Real.sq_sqrt hp_pos.le]
    have hrm : r + m = n := by omega
    rw [← hrm, pow_add]
    field_simp [hp_pos.ne']
    rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero m hp_pos.ne')]
  -- Bound `‖|EncX|⁻¹ * ∑_{x ∈ A} J x‖` using `hinter m hm`.
  let S := A.filter fun x => Tlin (x, g x) = bLin
  have hS_card : (S.card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨x0, hx0⟩ := hSne
      have hx0_eq : Tlin (x0, g x0) = bLin := (Finset.mem_filter.mp hx0).2
      have hsub : S = A.filter fun x => (x, g x) - (x0, g x0) ∈ W := by
        ext x
        simp only [S, W, Finset.mem_filter, LinearMap.mem_ker, map_sub, sub_eq_zero, hx0_eq]
      rw [hsub]
      exact hinter m hm_le (x0, g x0) W hW_dim
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      rw [hSne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hnorm_J : ∀ x ∈ A, ‖J x‖ ≤ if x ∈ S then (Real.sqrt (p : ℝ))⁻¹ ^ m else 0 := by
    intro x hx
    have hsq := hJ_sq x
    rw [hcardK] at hsq
    by_cases hxS : x ∈ S
    · have heq : Tlin (x, g x) = bLin := (Finset.mem_filter.mp hxS).2
      simp only [hxS, ↓reduceIte]
      simp only [heq, ↓reduceIte] at hsq
      have h1 : ‖J x‖ = (Real.sqrt (p : ℝ))⁻¹ ^ m := by
        have := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
        exact this
      exact h1.le
    · have hne : Tlin (x, g x) ≠ bLin := fun heq => hxS (Finset.mem_filter.mpr ⟨hx, heq⟩)
      simp only [hxS, ↓reduceIte]
      simp only [hne, ↓reduceIte] at hsq
      have : ‖J x‖ = 0 := sq_eq_zero_iff.mp hsq
      exact this.le
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card (EncX p n) : ℝ)⁻¹ * ‖∑ x ∈ A, J x‖
      ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ∑ x ∈ A, ‖J x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ∑ x ∈ A, (if x ∈ S then (Real.sqrt (p : ℝ))⁻¹ ^ m else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnorm_J) (by positivity)
    _ = (Fintype.card (EncX p n) : ℝ)⁻¹ * ((S.card : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ m) := by
        congr 1
        rw [← Finset.sum_filter]
        have hfilt : A.filter (fun x => x ∈ S) = S := by
          ext x; simp [S]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ((2 * Real.sqrt (p : ℝ)) ^ (n + m) * (Real.sqrt (p : ℝ))⁻¹ ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_card (by positivity)) (by positivity)
    _ ≤ (4 / Real.sqrt (p : ℝ)) ^ n := by
        rw [hX_card, Nat.cast_pow, mul_pow, pow_add (Real.sqrt (p : ℝ)) n m, mul_assoc,
          mul_assoc, ← mul_pow, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp_pos).ne', one_pow, mul_one]
        have h2pow : (2 : ℝ) ^ (n + m) ≤ (4 : ℝ) ^ n := by
          calc (2 : ℝ) ^ (n + m) ≤ (2 : ℝ) ^ (n + n) :=
                pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hm_le n)
            _ = (2 : ℝ) ^ (2 * n) := by congr 1; omega
            _ = ((2 : ℝ) ^ 2) ^ n := pow_mul 2 2 n
            _ = (4 : ℝ) ^ n := by norm_num
        have hsqrt_div : ((p : ℝ) ^ n)⁻¹ * ((Real.sqrt (p : ℝ)) ^ n) = ((Real.sqrt (p : ℝ)) ^ n)⁻¹ := by
          have hp_sq : (p : ℝ) ^ n = (Real.sqrt (p : ℝ)) ^ n * (Real.sqrt (p : ℝ)) ^ n := by
            rw [← mul_pow, Real.mul_self_sqrt hp_pos.le]
          rw [hp_sq]
          field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
        calc ((p : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (n + m) * Real.sqrt (p : ℝ) ^ n)
            = (2 : ℝ) ^ (n + m) * (((p : ℝ) ^ n)⁻¹ * Real.sqrt (p : ℝ) ^ n) := by ring
          _ = (2 : ℝ) ^ (n + m) * ((Real.sqrt (p : ℝ)) ^ n)⁻¹ := by rw [hsqrt_div]
          _ ≤ (4 : ℝ) ^ n * ((Real.sqrt (p : ℝ)) ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = (4 / Real.sqrt (p : ℝ)) ^ n := by rw [div_pow, div_eq_mul_inv]

end
end Conjectures.BenGreen.U4Lower
