import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part1
import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part2
import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part3Poisson
import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part3Bound

theorem Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert : (let U := fun (a x u v : ℝ) =>
  ((List.range 5).foldl (fun z : ℝ × ℝ => fun i =>
    let j := (i : ℝ) + 2
    (z.2, (x + 2*j + a - 1)*z.2 - (j-1)*(j+a-1)*z.1)) (u,v)).2
let N := fun a x => U a x 0 1
let D := fun a x => U a x 1 (x+a+1)
let R := fun a x => N a x / D a x
let L := fun (i : ℕ) (u : ℝ) =>
  (Finset.range (i+1)).sum fun k =>
    (-1 : ℝ)^k * (Nat.choose (i+2) (i-k) : ℝ) * u^k / (Nat.factorial k : ℝ)
let q := fun v : Fin 6 → ℤ =>
  2 * (Finset.univ.sum fun i => v i ^ 2) -
  2 * (v 0*v 1 + v 1*v 2 + v 2*v 3 + v 3*v 4 + v 2*v 5)
let b := (3 : ℝ) ^ ((1 : ℝ)/6)
let energy := fun v : {v : Fin 6 → ℤ // v ≠ 0} => ((b⁻¹ * (q v.val : ℝ)) ^ 4)⁻¹
(∀ x : ℝ, 0 < x →
  let f := fun t : ℝ => t * Real.exp (-t) / (x+t)
  let I := MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) f
  0 < D 1 x ∧ 0 < D 2 x ∧
  MeasureTheory.IntegrableOn f (Set.Ioi 0) MeasureTheory.volume ∧
  R 1 x ≤ I ∧ I ≤ (1 - 2 * R 2 x) / x) ∧
(∃ c : Fin 16 → ℚ,
  let P := fun x : ℝ => Finset.univ.sum fun i => (c i : ℝ) * L i.val (2*x)
  let Q := fun x : ℝ => Finset.univ.sum fun i : Fin 16 => (-1 : ℝ)^i.val * (c i : ℝ) * L i.val (2*x)
  let g := 3/4 + Q 0 - P 0
  (∀ x : ℝ, 0 < x → 0 ≤ x^3 + 3*x^2 + 6*x + 6 - x^4*P x ∧
    0 ≤ N 1 x + D 1 x * Q x) ∧
  92498/100000 < g ∧ 15016910/10^6 < g * Real.pi^4 / 6) ∧
(∀ v, v ≠ 0 → 0 < q v) ∧ Summable energy ∧ tsum energy < 15293571/1000000) := by
  refine ⟨LaguerreM6Part1.part1, LaguerreM6Part2.part2,
    LaguerreM6Part3Poisson.q_pos,
    LaguerreM6Part3Poisson.energy_mellin_split.1,
    LaguerreM6Part3Bound.energy_lt⟩
