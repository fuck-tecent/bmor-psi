import Mathlib.Computability.Partrec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace IterationClosure

private theorem natRec_eq_iterate (G : ℕ → ℕ) (b n : ℕ) :
    Nat.rec b (fun _ x => G x) n = G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg G ih

theorem computableVariableIterate {G count : ℕ → ℕ} (hG : Computable G)
    (hc : Computable count) : Computable fun b => G^[count b] b := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => G p.2) :=
    Computable₂.mk (hG.comp (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec hc Computable.id hs).of_eq fun b =>
    natRec_eq_iterate G b (count b)

theorem computableJump {G : ℕ → ℕ} (hG : Computable G) :
    Computable (fun b => G^[G^[99] b] b) :=
  computableVariableIterate hG (computableVariableIterate hG (Computable.const 99))

theorem computableJumpIterate {G : ℕ → ℕ} (hG : Computable G) (j : ℕ) :
    Computable ((fun (F : ℕ → ℕ) (b : ℕ) => F^[F^[99] b] b)^[j] G) := by
  induction j with
  | zero => exact hG
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact computableJump ih

end IterationClosure


private theorem computable_prefixSum {h : ℕ → ℕ} (hc : Computable h) :
    Computable (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), h j) := by
  have hstep : Computable₂ (fun (_ : ℕ) (s : ℕ × ℕ) => s.2 + h s.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum : Computable (fun n : ℕ => ∑ j ∈ Finset.range n, h j) := by
    apply (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq
    intro n
    change Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + h j) n = _
    induction n with
    | zero => simp
    | succ n ih => simp [Finset.sum_range_succ, ih]
  exact hsum.comp Computable.succ

namespace FaltingsComputability

private theorem addComputable {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun k => f k + g k) := Primrec.nat_add.to_comp.comp hf hg

private theorem mulComputable {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun k => f k * g k) := Primrec.nat_mul.to_comp.comp hf hg

private theorem powComputable {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun k => f k ^ g k) :=
  (show Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) from Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

end FaltingsComputability

open FaltingsComputability

theorem Conjectures.JoshiAbc.AlpogeEffectiveFaltingsComputableIterates : (let J := fun (G : ℕ → ℕ) (b : ℕ) => G^[G^[99] b] b;
let D := fun (k : ℕ) =>
  let b := k ^ 2;
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1);
  let Ab := 4 * k * (5 + (b + 2) * E + 2 * b);
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * k ^ 2);
  let Y := 7 * k * H * b * E ^ 3 * Ab ^ 2;
  100 * b * k * E ^ 3 * Ab * Y ^ (2 * b) + 100;
let P := fun (m : ℕ) => 2 ^ 2 ^ (100000 * m + 100000);
let C := fun (k : ℕ) =>
  let t := 1000 * k ^ 8;
  let s := 2 ^ 2 ^ 2 ^ (t + 4);
  (10 ^ 4 * k ^ 8 * ((P (2 * s * D (20 * s ^ 4)) + 1) * s + 1)) ^ 2;
let S := fun (k : ℕ) => 32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3);
let V := J^[7] (fun k => (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (C (S j) + 1) * (S j + 1));
∀ j : ℕ, Computable (J^[j] V)) := by
  intro J D P C S V j
  have hD : Computable D := by
    let b (k : ℕ) : ℕ := k ^ 2
    have hb : Computable b := (powComputable Computable.id (Computable.const 2))
    let E (k : ℕ) : ℕ := 100 * ((b k) + 1) * k * (10 ^ 4 * (b k) ^ 2 * (2 * (b k)) ^ (b k) * k + 1)
    have hE : Computable E := (mulComputable (mulComputable (mulComputable (Computable.const 100) (addComputable hb (Computable.const 1))) Computable.id) (addComputable (mulComputable (mulComputable (mulComputable (powComputable (Computable.const 10) (Computable.const 4)) (powComputable hb (Computable.const 2))) (powComputable (mulComputable (Computable.const 2) hb) hb)) Computable.id) (Computable.const 1)))
    let Ab (k : ℕ) : ℕ := 4 * k * (5 + ((b k) + 2) * (E k) + 2 * (b k))
    have hAb : Computable Ab := (mulComputable (mulComputable (Computable.const 4) Computable.id) (addComputable (addComputable (Computable.const 5) (mulComputable (addComputable hb (Computable.const 2)) hE)) (mulComputable (Computable.const 2) hb)))
    let H (k : ℕ) : ℕ := (3 ^ (25 + (b k)) * (E k) ^ ((b k) + 2)) ^ (8 * k ^ 2)
    have hH : Computable H := (powComputable (mulComputable (powComputable (Computable.const 3) (addComputable (Computable.const 25) hb)) (powComputable hE (addComputable hb (Computable.const 2)))) (mulComputable (Computable.const 8) (powComputable Computable.id (Computable.const 2))))
    let Y (k : ℕ) : ℕ := 7 * k * (H k) * (b k) * (E k) ^ 3 * (Ab k) ^ 2
    have hY : Computable Y := (mulComputable (mulComputable (mulComputable (mulComputable (mulComputable (Computable.const 7) Computable.id) hH) hb) (powComputable hE (Computable.const 3))) (powComputable hAb (Computable.const 2)))
    exact (addComputable (mulComputable (mulComputable (mulComputable (mulComputable (mulComputable (Computable.const 100) hb) Computable.id) (powComputable hE (Computable.const 3))) hAb) (powComputable hY (mulComputable (Computable.const 2) hb))) (Computable.const 100))
  have hP : Computable P := by
    exact (powComputable (Computable.const 2) (powComputable (Computable.const 2) (addComputable (mulComputable (Computable.const 100000) Computable.id) (Computable.const 100000))))
  have hC : Computable C := by
    let t (k : ℕ) : ℕ := 1000 * k ^ 8
    have ht : Computable t := (mulComputable (Computable.const 1000) (powComputable Computable.id (Computable.const 8)))
    let s (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ ((t k) + 4)
    have hs : Computable s := (powComputable (Computable.const 2) (powComputable (Computable.const 2) (powComputable (Computable.const 2) (addComputable ht (Computable.const 4)))))
    exact (powComputable (mulComputable (mulComputable (powComputable (Computable.const 10) (Computable.const 4)) (powComputable Computable.id (Computable.const 8))) (addComputable (mulComputable (addComputable (hP.comp (mulComputable (mulComputable (Computable.const 2) hs) (hD.comp (mulComputable (Computable.const 20) (powComputable hs (Computable.const 4)))))) (Computable.const 1)) hs) (Computable.const 1))) (Computable.const 2))
  have hS : Computable S := by
    exact (mulComputable (mulComputable (Computable.const 32) (powComputable (addComputable Computable.id (Computable.const 1)) (Computable.const 2))) (addComputable (addComputable (mulComputable (mulComputable (Computable.const 128) (powComputable (addComputable Computable.id (Computable.const 2)) (Computable.const 2))) (powComputable (addComputable Computable.id (Computable.const 2)) (Computable.const 5))) (mulComputable (Computable.const 16) (powComputable (addComputable Computable.id (Computable.const 2)) (Computable.const 5)))) (mulComputable (Computable.const 16) (powComputable (addComputable Computable.id (Computable.const 1)) (Computable.const 3)))))
  apply IterationClosure.computableJumpIterate _ j
  apply IterationClosure.computableJumpIterate _ 7
  apply addComputable
  · exact (powComputable (addComputable Computable.id (Computable.const 2)) (addComputable Computable.id (Computable.const 2)))
  · apply computable_prefixSum
    exact (mulComputable (addComputable (hC.comp (hS.comp Computable.id)) (Computable.const 1)) (addComputable (hS.comp Computable.id) (Computable.const 1)))
