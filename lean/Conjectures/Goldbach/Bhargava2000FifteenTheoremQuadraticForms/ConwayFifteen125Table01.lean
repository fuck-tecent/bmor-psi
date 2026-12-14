import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125TableCore

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private def small01 (k n : ℕ) : Option (Fin 4 → ℤ) :=
  match k, n with
  | 1, 10 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 1, 15 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 1, 35 => some ![(2 : ℤ), (-1 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 2, 10 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 2, 15 => some ![(2 : ℤ), (-1 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 2, 35 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 2, 65 => some ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 2, 85 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 2, 110 => some ![(2 : ℤ), (-2 : ℤ), (0 : ℤ), (-7 : ℤ)]
  | 2, 135 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 2, 165 => some ![(1 : ℤ), (-3 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 2, 265 => some ![(2 : ℤ), (0 : ℤ), (3 : ℤ), (-12 : ℤ)]
  | 2, 365 => some ![(1 : ℤ), (-2 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 2, 465 => some ![(2 : ℤ), (0 : ℤ), (3 : ℤ), (-16 : ℤ)]
  | 2, 565 => some ![(0 : ℤ), (-4 : ℤ), (5 : ℤ), (-17 : ℤ)]
  | 2, 665 => some ![(2 : ℤ), (-2 : ℤ), (3 : ℤ), (-19 : ℤ)]
  | 3, 10 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 3, 15 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 3, 35 => some ![(0 : ℤ), (-2 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 3, 65 => some ![(3 : ℤ), (-2 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 3, 85 => some ![(1 : ℤ), (-4 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 3, 90 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-5 : ℤ)]
  | 3, 110 => some ![(1 : ℤ), (-2 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 3, 135 => some ![(3 : ℤ), (-3 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 3, 185 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 3, 190 => some ![(1 : ℤ), (-2 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 3, 210 => some ![(0 : ℤ), (-3 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 3, 235 => some ![(0 : ℤ), (-2 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 3, 290 => some ![(4 : ℤ), (-2 : ℤ), (-1 : ℤ), (-9 : ℤ)]
  | 3, 390 => some ![(1 : ℤ), (-5 : ℤ), (2 : ℤ), (-11 : ℤ)]
  | 3, 490 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-13 : ℤ)]
  | 3, 590 => some ![(3 : ℤ), (-4 : ℤ), (3 : ℤ), (-14 : ℤ)]
  | 3, 690 => some ![(2 : ℤ), (-7 : ℤ), (0 : ℤ), (-14 : ℤ)]
  | 3, 790 => some ![(1 : ℤ), (-6 : ℤ), (3 : ℤ), (-16 : ℤ)]
  | 3, 890 => some ![(6 : ℤ), (-4 : ℤ), (5 : ℤ), (-17 : ℤ)]
  | 3, 990 => some ![(3 : ℤ), (-6 : ℤ), (3 : ℤ), (-18 : ℤ)]
  | 3, 1090 => some ![(2 : ℤ), (-6 : ℤ), (3 : ℤ), (-19 : ℤ)]
  | 4, 10 => some ![(2 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 4, 15 => some ![(0 : ℤ), (-2 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 4, 35 => some ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 4, 65 => some ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 4, 85 => some ![(0 : ℤ), (-2 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 4, 90 => some ![(2 : ℤ), (-3 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 4, 110 => some ![(1 : ℤ), (-4 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 4, 115 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-5 : ℤ)]
  | 4, 135 => some ![(0 : ℤ), (-5 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 4, 185 => some ![(3 : ℤ), (-4 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 4, 210 => some ![(2 : ℤ), (-3 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 4, 215 => some ![(1 : ℤ), (-3 : ℤ), (0 : ℤ), (-7 : ℤ)]
  | 4, 235 => some ![(4 : ℤ), (-4 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 4, 285 => some ![(3 : ℤ), (-4 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 4, 310 => some ![(0 : ℤ), (-1 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 4, 315 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 4, 335 => some ![(3 : ℤ), (-3 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 4, 415 => some ![(3 : ℤ), (-7 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 4, 515 => some ![(4 : ℤ), (-4 : ℤ), (1 : ℤ), (-11 : ℤ)]
  | 4, 615 => some ![(4 : ℤ), (-5 : ℤ), (3 : ℤ), (-12 : ℤ)]
  | 4, 715 => some ![(0 : ℤ), (-6 : ℤ), (3 : ℤ), (-13 : ℤ)]
  | 4, 815 => some ![(2 : ℤ), (-5 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 4, 915 => some ![(1 : ℤ), (-9 : ℤ), (4 : ℤ), (-14 : ℤ)]
  | 4, 1015 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-16 : ℤ)]
  | 4, 1115 => some ![(4 : ℤ), (0 : ℤ), (3 : ℤ), (-17 : ℤ)]
  | 4, 1215 => some ![(3 : ℤ), (-7 : ℤ), (2 : ℤ), (-17 : ℤ)]
  | 4, 1315 => some ![(0 : ℤ), (-5 : ℤ), (1 : ℤ), (-18 : ℤ)]
  | 4, 1415 => some ![(2 : ℤ), (-4 : ℤ), (5 : ℤ), (-19 : ℤ)]
  | 4, 1515 => some ![(8 : ℤ), (-6 : ℤ), (5 : ℤ), (-19 : ℤ)]
  | 5, 10 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 5, 15 => some ![(1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 5, 35 => some ![(2 : ℤ), (-1 : ℤ), (-1 : ℤ), (-2 : ℤ)]
  | 5, 65 => some ![(1 : ℤ), (-2 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 5, 85 => some ![(0 : ℤ), (-2 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 5, 90 => some ![(2 : ℤ), (-1 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 5, 110 => some ![(1 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 5, 115 => some ![(2 : ℤ), (-3 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 5, 135 => some ![(1 : ℤ), (-5 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 5, 185 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 5, 210 => some ![(4 : ℤ), (-3 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 5, 235 => some ![(3 : ℤ), (-5 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 5, 285 => some ![(4 : ℤ), (-4 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 5, 310 => some ![(0 : ℤ), (-1 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 5, 335 => some ![(3 : ℤ), (-3 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 5, 385 => some ![(2 : ℤ), (-6 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 5, 410 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 5, 435 => some ![(5 : ℤ), (-3 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 6, 10 => some ![(2 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 6, 15 => some ![(1 : ℤ), (-2 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 6, 35 => some ![(0 : ℤ), (-1 : ℤ), (-1 : ℤ), (-2 : ℤ)]
  | 6, 65 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 6, 85 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 6, 90 => some ![(2 : ℤ), (-4 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 6, 110 => some ![(3 : ℤ), (-2 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 6, 115 => some ![(1 : ℤ), (-3 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 6, 135 => some ![(0 : ℤ), (-3 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 6, 165 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-5 : ℤ)]
  | 6, 185 => some ![(2 : ℤ), (-6 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 6, 210 => some ![(1 : ℤ), (0 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 6, 235 => some ![(1 : ℤ), (-3 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 6, 265 => some ![(0 : ℤ), (-4 : ℤ), (-1 : ℤ), (-6 : ℤ)]
  | 6, 285 => some ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 6, 310 => some ![(4 : ℤ), (-2 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 6, 335 => some ![(0 : ℤ), (-5 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 6, 365 => some ![(6 : ℤ), (-4 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 6, 385 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 6, 410 => some ![(6 : ℤ), (-1 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 6, 435 => some ![(1 : ℤ), (-5 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 6, 465 => some ![(3 : ℤ), (-6 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 6, 485 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 6, 510 => some ![(1 : ℤ), (-4 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 6, 535 => some ![(3 : ℤ), (-4 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 6, 565 => some ![(4 : ℤ), (-6 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 6, 665 => some ![(3 : ℤ), (-9 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 6, 765 => some ![(2 : ℤ), (-2 : ℤ), (-1 : ℤ), (-11 : ℤ)]
  | 6, 865 => some ![(3 : ℤ), (-2 : ℤ), (4 : ℤ), (-12 : ℤ)]
  | 6, 965 => some ![(1 : ℤ), (-8 : ℤ), (2 : ℤ), (-12 : ℤ)]
  | 6, 1065 => some ![(0 : ℤ), (-6 : ℤ), (1 : ℤ), (-13 : ℤ)]
  | 6, 1165 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 6, 1265 => some ![(0 : ℤ), (-8 : ℤ), (3 : ℤ), (-14 : ℤ)]
  | 6, 1365 => some ![(5 : ℤ), (-10 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 6, 1465 => some ![(1 : ℤ), (-12 : ℤ), (0 : ℤ), (-14 : ℤ)]
  | 6, 1565 => some ![(1 : ℤ), (-6 : ℤ), (2 : ℤ), (-16 : ℤ)]
  | 6, 1665 => some ![(1 : ℤ), (-8 : ℤ), (0 : ℤ), (-16 : ℤ)]
  | 6, 1765 => some ![(4 : ℤ), (-6 : ℤ), (3 : ℤ), (-17 : ℤ)]
  | 6, 1865 => some ![(5 : ℤ), (-9 : ℤ), (4 : ℤ), (-17 : ℤ)]
  | 6, 1965 => some ![(1 : ℤ), (-6 : ℤ), (2 : ℤ), (-18 : ℤ)]
  | 6, 2065 => some ![(0 : ℤ), (-8 : ℤ), (7 : ℤ), (-18 : ℤ)]
  | 6, 2165 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-19 : ℤ)]
  | 6, 2265 => some ![(3 : ℤ), (-9 : ℤ), (4 : ℤ), (-19 : ℤ)]
  | 7, 10 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 7, 15 => some ![(0 : ℤ), (-2 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 7, 35 => some ![(2 : ℤ), (-1 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 7, 65 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 7, 85 => some ![(2 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 7, 90 => some ![(3 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 7, 110 => some ![(1 : ℤ), (0 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 7, 115 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 7, 135 => some ![(1 : ℤ), (-3 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 7, 165 => some ![(0 : ℤ), (-4 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 7, 185 => some ![(1 : ℤ), (-6 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 7, 190 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-5 : ℤ)]
  | 7, 210 => some ![(0 : ℤ), (-7 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 7, 235 => some ![(5 : ℤ), (-7 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 7, 285 => some ![(1 : ℤ), (-4 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 7, 290 => some ![(6 : ℤ), (-1 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 7, 310 => some ![(3 : ℤ), (-4 : ℤ), (-1 : ℤ), (-6 : ℤ)]
  | 7, 335 => some ![(1 : ℤ), (0 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 7, 385 => some ![(1 : ℤ), (-5 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 7, 390 => some ![(6 : ℤ), (-2 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 7, 410 => some ![(2 : ℤ), (-6 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 7, 435 => some ![(1 : ℤ), (-6 : ℤ), (-1 : ℤ), (-7 : ℤ)]
  | 7, 485 => some ![(4 : ℤ), (-4 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 7, 490 => some ![(2 : ℤ), (-5 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 7, 510 => some ![(1 : ℤ), (-6 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 7, 535 => some ![(0 : ℤ), (-7 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 7, 585 => some ![(0 : ℤ), (-3 : ℤ), (0 : ℤ), (-9 : ℤ)]
  | 7, 590 => some ![(2 : ℤ), (-4 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 7, 610 => some ![(3 : ℤ), (-5 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 7, 635 => some ![(3 : ℤ), (-6 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 7, 690 => some ![(2 : ℤ), (-8 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 7, 790 => some ![(0 : ℤ), (-10 : ℤ), (-1 : ℤ), (-9 : ℤ)]
  | 7, 890 => some ![(1 : ℤ), (-5 : ℤ), (4 : ℤ), (-11 : ℤ)]
  | 7, 990 => some ![(1 : ℤ), (-2 : ℤ), (3 : ℤ), (-12 : ℤ)]
  | 7, 1090 => some ![(0 : ℤ), (-7 : ℤ), (4 : ℤ), (-12 : ℤ)]
  | 7, 1190 => some ![(2 : ℤ), (-2 : ℤ), (5 : ℤ), (-13 : ℤ)]
  | 7, 1290 => some ![(0 : ℤ), (-8 : ℤ), (1 : ℤ), (-13 : ℤ)]
  | 7, 1390 => some ![(2 : ℤ), (-5 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 7, 1490 => some ![(10 : ℤ), (-5 : ℤ), (4 : ℤ), (-14 : ℤ)]
  | 7, 1590 => some ![(13 : ℤ), (-6 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 7, 1690 => some ![(4 : ℤ), (-13 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 7, 1790 => some ![(1 : ℤ), (-4 : ℤ), (5 : ℤ), (-16 : ℤ)]
  | 7, 1890 => some ![(0 : ℤ), (-7 : ℤ), (0 : ℤ), (-16 : ℤ)]
  | 7, 1990 => some ![(4 : ℤ), (-2 : ℤ), (3 : ℤ), (-17 : ℤ)]
  | 7, 2090 => some ![(5 : ℤ), (-7 : ℤ), (4 : ℤ), (-17 : ℤ)]
  | 7, 2190 => some ![(0 : ℤ), (-8 : ℤ), (-1 : ℤ), (-17 : ℤ)]
  | 7, 2290 => some ![(6 : ℤ), (-5 : ℤ), (4 : ℤ), (-18 : ℤ)]
  | 7, 2390 => some ![(5 : ℤ), (-8 : ℤ), (1 : ℤ), (-18 : ℤ)]
  | 7, 2490 => some ![(0 : ℤ), (-4 : ℤ), (3 : ℤ), (-19 : ℤ)]
  | 7, 2590 => some ![(2 : ℤ), (-8 : ℤ), (3 : ℤ), (-19 : ℤ)]
  | 7, 2690 => some ![(1 : ℤ), (-9 : ℤ), (0 : ℤ), (-19 : ℤ)]
  | 8, 10 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 8, 15 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 8, 35 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 8, 65 => some ![(1 : ℤ), (-4 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 8, 85 => some ![(0 : ℤ), (-1 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 8, 90 => some ![(0 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 8, 110 => some ![(3 : ℤ), (-3 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 8, 115 => some ![(0 : ℤ), (-4 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 8, 135 => some ![(1 : ℤ), (-1 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 8, 165 => some ![(1 : ℤ), (-4 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 8, 185 => some ![(5 : ℤ), (-4 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 8, 190 => some ![(3 : ℤ), (-4 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 8, 210 => some ![(8 : ℤ), (-3 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 8, 215 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-5 : ℤ)]
  | 8, 235 => some ![(3 : ℤ), (-7 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 8, 285 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 8, 310 => some ![(2 : ℤ), (-3 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 8, 315 => some ![(3 : ℤ), (-3 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 8, 335 => some ![(2 : ℤ), (-5 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 8, 385 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 8, 410 => some ![(0 : ℤ), (-3 : ℤ), (0 : ℤ), (-7 : ℤ)]
  | 8, 415 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 8, 435 => some ![(1 : ℤ), (-5 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 8, 485 => some ![(2 : ℤ), (-7 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 8, 510 => some ![(1 : ℤ), (-2 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 8, 515 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 8, 535 => some ![(4 : ℤ), (-3 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 8, 585 => some ![(1 : ℤ), (-6 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 8, 610 => some ![(0 : ℤ), (-7 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 8, 615 => some ![(4 : ℤ), (-7 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 8, 635 => some ![(1 : ℤ), (-1 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 8, 685 => some ![(0 : ℤ), (-5 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 8, 710 => some ![(5 : ℤ), (-5 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 8, 715 => some ![(2 : ℤ), (-6 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 8, 735 => some ![(8 : ℤ), (-4 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 8, 815 => some ![(4 : ℤ), (-8 : ℤ), (-1 : ℤ), (-9 : ℤ)]
  | 8, 915 => some ![(5 : ℤ), (-11 : ℤ), (0 : ℤ), (-9 : ℤ)]
  | 8, 1015 => some ![(6 : ℤ), (-4 : ℤ), (3 : ℤ), (-11 : ℤ)]
  | 8, 1115 => some ![(3 : ℤ), (-9 : ℤ), (2 : ℤ), (-11 : ℤ)]
  | 8, 1215 => some ![(4 : ℤ), (-3 : ℤ), (-1 : ℤ), (-12 : ℤ)]
  | 8, 1315 => some ![(1 : ℤ), (-9 : ℤ), (0 : ℤ), (-12 : ℤ)]
  | 8, 1415 => some ![(0 : ℤ), (-4 : ℤ), (-1 : ℤ), (-13 : ℤ)]
  | 8, 1515 => some ![(1 : ℤ), (-9 : ℤ), (0 : ℤ), (-13 : ℤ)]
  | 8, 1615 => some ![(6 : ℤ), (-5 : ℤ), (3 : ℤ), (-14 : ℤ)]
  | 8, 1715 => some ![(0 : ℤ), (-9 : ℤ), (5 : ℤ), (-14 : ℤ)]
  | 8, 1815 => some ![(3 : ℤ), (-9 : ℤ), (-2 : ℤ), (-14 : ℤ)]
  | 8, 1915 => some ![(3 : ℤ), (-13 : ℤ), (0 : ℤ), (-14 : ℤ)]
  | 8, 2015 => some ![(0 : ℤ), (-3 : ℤ), (3 : ℤ), (-16 : ℤ)]
  | 8, 2115 => some ![(2 : ℤ), (-7 : ℤ), (5 : ℤ), (-16 : ℤ)]
  | 8, 2215 => some ![(7 : ℤ), (-9 : ℤ), (2 : ℤ), (-16 : ℤ)]
  | 8, 2315 => some ![(1 : ℤ), (-5 : ℤ), (2 : ℤ), (-17 : ℤ)]
  | 8, 2415 => some ![(2 : ℤ), (-8 : ℤ), (1 : ℤ), (-17 : ℤ)]
  | 8, 2515 => some ![(3 : ℤ), (-11 : ℤ), (2 : ℤ), (-17 : ℤ)]
  | 8, 2615 => some ![(2 : ℤ), (-5 : ℤ), (1 : ℤ), (-18 : ℤ)]
  | 8, 2715 => some ![(5 : ℤ), (-9 : ℤ), (4 : ℤ), (-18 : ℤ)]
  | 8, 2815 => some ![(6 : ℤ), (-11 : ℤ), (5 : ℤ), (-18 : ℤ)]
  | 8, 2915 => some ![(1 : ℤ), (-7 : ℤ), (4 : ℤ), (-19 : ℤ)]
  | 8, 3015 => some ![(8 : ℤ), (-8 : ℤ), (5 : ℤ), (-19 : ℤ)]
  | 8, 3115 => some ![(2 : ℤ), (-12 : ℤ), (5 : ℤ), (-19 : ℤ)]
  | 9, 10 => some ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 9, 15 => some ![(2 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 9, 35 => some ![(1 : ℤ), (-3 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 9, 65 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-2 : ℤ)]
  | 9, 85 => some ![(2 : ℤ), (0 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 9, 90 => some ![(1 : ℤ), (-2 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 9, 110 => some ![(0 : ℤ), (-3 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 9, 115 => some ![(4 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 9, 135 => some ![(2 : ℤ), (-5 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 9, 165 => some ![(0 : ℤ), (-2 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 9, 185 => some ![(3 : ℤ), (-4 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 9, 190 => some ![(1 : ℤ), (-4 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 9, 210 => some ![(4 : ℤ), (-5 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 9, 215 => some ![(0 : ℤ), (-5 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 9, 235 => some ![(2 : ℤ), (-3 : ℤ), (-3 : ℤ), (-4 : ℤ)]
  | 9, 285 => some ![(0 : ℤ), (-8 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 9, 310 => some ![(2 : ℤ), (-9 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 9, 335 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 9, 385 => some ![(6 : ℤ), (-4 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 9, 410 => some ![(6 : ℤ), (-5 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 9, 435 => some ![(1 : ℤ), (-1 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 9, 485 => some ![(3 : ℤ), (-4 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 9, 510 => some ![(0 : ℤ), (-5 : ℤ), (-1 : ℤ), (-7 : ℤ)]
  | 9, 535 => some ![(2 : ℤ), (-7 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 9, 585 => some ![(1 : ℤ), (-2 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 9, 610 => some ![(4 : ℤ), (-3 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 9, 635 => some ![(3 : ℤ), (-5 : ℤ), (0 : ℤ), (-8 : ℤ)]
  | 9, 685 => some ![(4 : ℤ), (-6 : ℤ), (-1 : ℤ), (-8 : ℤ)]
  | 9, 710 => some ![(3 : ℤ), (-8 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 9, 735 => some ![(1 : ℤ), (-3 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 9, 785 => some ![(0 : ℤ), (-6 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 9, 810 => some ![(3 : ℤ), (-6 : ℤ), (0 : ℤ), (-9 : ℤ)]
  | 9, 835 => some ![(0 : ℤ), (-7 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 10, 10 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 15 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 10, 35 => some ![(0 : ℤ), (-3 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 10, 65 => some ![(4 : ℤ), (-2 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 10, 85 => some ![(2 : ℤ), (-4 : ℤ), (-1 : ℤ), (-2 : ℤ)]
  | 10, 90 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 10, 110 => some ![(1 : ℤ), (-2 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 10, 115 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-3 : ℤ)]
  | 10, 135 => some ![(4 : ℤ), (-3 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 10, 165 => some ![(0 : ℤ), (-2 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 185 => some ![(2 : ℤ), (-2 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 10, 190 => some ![(1 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 210 => some ![(0 : ℤ), (-5 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 10, 215 => some ![(1 : ℤ), (-5 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 10, 235 => some ![(5 : ℤ), (-5 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 10, 265 => some ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-5 : ℤ)]
  | 10, 285 => some ![(0 : ℤ), (-8 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 310 => some ![(3 : ℤ), (-8 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 10, 335 => some ![(0 : ℤ), (-9 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 10, 365 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 10, 385 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 10, 410 => some ![(0 : ℤ), (-5 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 10, 435 => some ![(5 : ℤ), (-5 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 10, 465 => some ![(4 : ℤ), (-6 : ℤ), (-1 : ℤ), (-6 : ℤ)]
  | 10, 485 => some ![(1 : ℤ), (-1 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 10, 510 => some ![(3 : ℤ), (-2 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 10, 535 => some ![(2 : ℤ), (-5 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 10, 565 => some ![(0 : ℤ), (-6 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 10, 585 => some ![(2 : ℤ), (-6 : ℤ), (-1 : ℤ), (-7 : ℤ)]
  | 10, 610 => some ![(1 : ℤ), (-8 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 10, 635 => some ![(2 : ℤ), (-1 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 10, 665 => some ![(2 : ℤ), (-4 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 10, 685 => some ![(5 : ℤ), (-4 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 10, 710 => some ![(3 : ℤ), (-6 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 10, 735 => some ![(3 : ℤ), (-7 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 10, 765 => some ![(3 : ℤ), (-8 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 10, 785 => some ![(1 : ℤ), (-8 : ℤ), (4 : ℤ), (-8 : ℤ)]
  | 10, 810 => some ![(1 : ℤ), (-2 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 10, 835 => some ![(3 : ℤ), (-4 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 10, 865 => some ![(0 : ℤ), (-4 : ℤ), (-1 : ℤ), (-9 : ℤ)]
  | 10, 885 => some ![(4 : ℤ), (-6 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 10, 910 => some ![(9 : ℤ), (-4 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 10, 935 => some ![(2 : ℤ), (-7 : ℤ), (-1 : ℤ), (-9 : ℤ)]
  | 10, 965 => some ![(3 : ℤ), (-9 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 10, 1065 => some ![(8 : ℤ), (-10 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 10, 1165 => some ![(3 : ℤ), (-13 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 10, 1265 => some ![(0 : ℤ), (-6 : ℤ), (1 : ℤ), (-11 : ℤ)]
  | 10, 1365 => some ![(1 : ℤ), (-9 : ℤ), (4 : ℤ), (-11 : ℤ)]
  | 10, 1465 => some ![(3 : ℤ), (-4 : ℤ), (4 : ℤ), (-12 : ℤ)]
  | 10, 1565 => some ![(4 : ℤ), (-8 : ℤ), (1 : ℤ), (-12 : ℤ)]
  | 10, 1665 => some ![(0 : ℤ), (-2 : ℤ), (3 : ℤ), (-13 : ℤ)]
  | 10, 1765 => some ![(3 : ℤ), (-7 : ℤ), (2 : ℤ), (-13 : ℤ)]
  | 10, 1865 => some ![(4 : ℤ), (-8 : ℤ), (-1 : ℤ), (-13 : ℤ)]
  | 10, 1965 => some ![(3 : ℤ), (-4 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 10, 2065 => some ![(0 : ℤ), (-8 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 10, 2165 => some ![(1 : ℤ), (-8 : ℤ), (-2 : ℤ), (-14 : ℤ)]
  | 10, 2265 => some ![(7 : ℤ), (-12 : ℤ), (4 : ℤ), (-14 : ℤ)]
  | 10, 2365 => some ![(6 : ℤ), (-14 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 10, 2465 => some ![(4 : ℤ), (-16 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 10, 2565 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-16 : ℤ)]
  | 10, 2665 => some ![(2 : ℤ), (-8 : ℤ), (1 : ℤ), (-16 : ℤ)]
  | 10, 2765 => some ![(7 : ℤ), (-10 : ℤ), (2 : ℤ), (-16 : ℤ)]
  | 10, 2865 => some ![(0 : ℤ), (-4 : ℤ), (3 : ℤ), (-17 : ℤ)]
  | 10, 2965 => some ![(2 : ℤ), (-8 : ℤ), (3 : ℤ), (-17 : ℤ)]
  | 10, 3065 => some ![(2 : ℤ), (-10 : ℤ), (1 : ℤ), (-17 : ℤ)]
  | 10, 3165 => some ![(4 : ℤ), (-12 : ℤ), (1 : ℤ), (-17 : ℤ)]
  | 10, 3265 => some ![(4 : ℤ), (-6 : ℤ), (3 : ℤ), (-18 : ℤ)]
  | 10, 3365 => some ![(7 : ℤ), (-8 : ℤ), (2 : ℤ), (-18 : ℤ)]
  | 10, 3465 => some ![(0 : ℤ), (-12 : ℤ), (3 : ℤ), (-18 : ℤ)]
  | 10, 3565 => some ![(3 : ℤ), (-3 : ℤ), (4 : ℤ), (-19 : ℤ)]
  | 10, 3665 => some ![(4 : ℤ), (-6 : ℤ), (1 : ℤ), (-19 : ℤ)]
  | 10, 3765 => some ![(7 : ℤ), (-9 : ℤ), (2 : ℤ), (-19 : ℤ)]
  | 10, 3865 => some ![(0 : ℤ), (-12 : ℤ), (1 : ℤ), (-19 : ℤ)]
  | _, _ => none

set_option maxHeartbeats 2000000 in
private theorem route_check_01_1 :
    routeValidCheck 0 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_1 : RouteValid 0 1 1 :=
  routeValid_of_check route_check_01_1

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_1 :
    smallSoundCheck 0 1 1 (small01 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_1 :
    SmallSound 0 1 1 (small01 1) :=
  smallSound_of_check sound_check_01_1

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_1 :
    smallCompleteCheck 0 1 1 (small01 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_1 :
    SmallComplete 0 1 1 (small01 1) :=
  smallComplete_of_check complete_check_01_1

set_option maxHeartbeats 2000000 in
theorem represents_01_1 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 1 n := by
  apply represents_all_of_route route_01_1
  · intro n s hle hrep
    exact represents_child01 (d := 20) (k := 1) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_1 sound_01_1 complete_01_1
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_2 :
    routeValidCheck 0 1 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_2 : RouteValid 0 1 2 :=
  routeValid_of_check route_check_01_2

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_2 :
    smallSoundCheck 0 1 2 (small01 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_2 :
    SmallSound 0 1 2 (small01 2) :=
  smallSound_of_check sound_check_01_2

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_2 :
    smallCompleteCheck 0 1 2 (small01 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_2 :
    SmallComplete 0 1 2 (small01 2) :=
  smallComplete_of_check complete_check_01_2

set_option maxHeartbeats 2000000 in
theorem represents_01_2 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 2 n := by
  apply represents_all_of_route route_01_2
  · intro n s hle hrep
    exact represents_child01 (d := 45) (k := 2) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_2 sound_01_2 complete_01_2
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_3 :
    routeValidCheck 0 1 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_3 : RouteValid 0 1 3 :=
  routeValid_of_check route_check_01_3

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_3 :
    smallSoundCheck 0 1 3 (small01 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_3 :
    SmallSound 0 1 3 (small01 3) :=
  smallSound_of_check sound_check_01_3

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_3 :
    smallCompleteCheck 0 1 3 (small01 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_3 :
    SmallComplete 0 1 3 (small01 3) :=
  smallComplete_of_check complete_check_01_3

set_option maxHeartbeats 2000000 in
theorem represents_01_3 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 3 n := by
  apply represents_all_of_route route_01_3
  · intro n s hle hrep
    exact represents_child01 (d := 70) (k := 3) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_3 sound_01_3 complete_01_3
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_4 :
    routeValidCheck 0 1 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_4 : RouteValid 0 1 4 :=
  routeValid_of_check route_check_01_4

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_4 :
    smallSoundCheck 0 1 4 (small01 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_4 :
    SmallSound 0 1 4 (small01 4) :=
  smallSound_of_check sound_check_01_4

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_4 :
    smallCompleteCheck 0 1 4 (small01 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_4 :
    SmallComplete 0 1 4 (small01 4) :=
  smallComplete_of_check complete_check_01_4

set_option maxHeartbeats 2000000 in
theorem represents_01_4 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 4 n := by
  apply represents_all_of_route route_01_4
  · intro n s hle hrep
    exact represents_child01 (d := 95) (k := 4) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_4 sound_01_4 complete_01_4
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_5 :
    routeValidCheck 0 1 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_5 : RouteValid 0 1 5 :=
  routeValid_of_check route_check_01_5

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_5 :
    smallSoundCheck 0 1 5 (small01 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_5 :
    SmallSound 0 1 5 (small01 5) :=
  smallSound_of_check sound_check_01_5

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_5 :
    smallCompleteCheck 0 1 5 (small01 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_5 :
    SmallComplete 0 1 5 (small01 5) :=
  smallComplete_of_check complete_check_01_5

set_option maxHeartbeats 2000000 in
theorem represents_01_5 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 5 n := by
  apply represents_all_of_route route_01_5
  · intro n s hle hrep
    exact represents_child01 (d := 120) (k := 5) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_5 sound_01_5 complete_01_5
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_6 :
    routeValidCheck 0 1 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_6 : RouteValid 0 1 6 :=
  routeValid_of_check route_check_01_6

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_6 :
    smallSoundCheck 0 1 6 (small01 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_6 :
    SmallSound 0 1 6 (small01 6) :=
  smallSound_of_check sound_check_01_6

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_6 :
    smallCompleteCheck 0 1 6 (small01 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_6 :
    SmallComplete 0 1 6 (small01 6) :=
  smallComplete_of_check complete_check_01_6

set_option maxHeartbeats 2000000 in
theorem represents_01_6 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 6 n := by
  apply represents_all_of_route route_01_6
  · intro n s hle hrep
    exact represents_child01 (d := 145) (k := 6) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_6 sound_01_6 complete_01_6
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_7 :
    routeValidCheck 0 1 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_7 : RouteValid 0 1 7 :=
  routeValid_of_check route_check_01_7

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_7 :
    smallSoundCheck 0 1 7 (small01 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_7 :
    SmallSound 0 1 7 (small01 7) :=
  smallSound_of_check sound_check_01_7

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_7 :
    smallCompleteCheck 0 1 7 (small01 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_7 :
    SmallComplete 0 1 7 (small01 7) :=
  smallComplete_of_check complete_check_01_7

set_option maxHeartbeats 2000000 in
theorem represents_01_7 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 7 n := by
  apply represents_all_of_route route_01_7
  · intro n s hle hrep
    exact represents_child01 (d := 170) (k := 7) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_7 sound_01_7 complete_01_7
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_8 :
    routeValidCheck 0 1 8 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_8 : RouteValid 0 1 8 :=
  routeValid_of_check route_check_01_8

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_8 :
    smallSoundCheck 0 1 8 (small01 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_8 :
    SmallSound 0 1 8 (small01 8) :=
  smallSound_of_check sound_check_01_8

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_8 :
    smallCompleteCheck 0 1 8 (small01 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_8 :
    SmallComplete 0 1 8 (small01 8) :=
  smallComplete_of_check complete_check_01_8

set_option maxHeartbeats 2000000 in
theorem represents_01_8 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 8 n := by
  apply represents_all_of_route route_01_8
  · intro n s hle hrep
    exact represents_child01 (d := 195) (k := 8) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_8 sound_01_8 complete_01_8
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_9 :
    routeValidCheck 0 1 9 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_9 : RouteValid 0 1 9 :=
  routeValid_of_check route_check_01_9

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_9 :
    smallSoundCheck 0 1 9 (small01 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_9 :
    SmallSound 0 1 9 (small01 9) :=
  smallSound_of_check sound_check_01_9

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_9 :
    smallCompleteCheck 0 1 9 (small01 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_9 :
    SmallComplete 0 1 9 (small01 9) :=
  smallComplete_of_check complete_check_01_9

set_option maxHeartbeats 2000000 in
theorem represents_01_9 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 9 n := by
  apply represents_all_of_route route_01_9
  · intro n s hle hrep
    exact represents_child01 (d := 220) (k := 9) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_9 sound_01_9 complete_01_9
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_01_10 :
    routeValidCheck 0 1 10 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_01_10 : RouteValid 0 1 10 :=
  routeValid_of_check route_check_01_10

set_option maxHeartbeats 2000000 in
private theorem sound_check_01_10 :
    smallSoundCheck 0 1 10 (small01 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_01_10 :
    SmallSound 0 1 10 (small01 10) :=
  smallSound_of_check sound_check_01_10

set_option maxHeartbeats 2000000 in
private theorem complete_check_01_10 :
    smallCompleteCheck 0 1 10 (small01 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_01_10 :
    SmallComplete 0 1 10 (small01 10) :=
  smallComplete_of_check complete_check_01_10

set_option maxHeartbeats 2000000 in
theorem represents_01_10 :
    ∀ n : ℕ, 0 < n → ChildRep 0 1 10 n := by
  apply represents_all_of_route route_01_10
  · intro n s hle hrep
    exact represents_child01 (d := 245) (k := 10) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_01_10 sound_01_10 complete_01_10
      hn hn4 hn25 hlt

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
