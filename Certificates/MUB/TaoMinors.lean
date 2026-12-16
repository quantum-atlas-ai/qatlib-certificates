/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Std

/-!
# Exact minor checks for the six-dimensional Tao matrix

Encode the matrix by exponents of a primitive cube root of unity. The two
coordinates of each determinant are coefficients in the Eisenstein basis.
This finite check concerns one matrix and does not exclude a fourth basis.
-/

@[expose] public section

namespace Certificates.MUB.TaoMinors

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A row or column selection uses three indices in increasing order. -/
abbrev Triple := Fin 6 × Fin 6 × Fin 6

/-- All increasing triples in lexicographic order. -/
def triples : Fin 20 → Triple :=
  (#v[(0, 1, 2),
    (0, 1, 3),
    (0, 1, 4),
    (0, 1, 5),
    (0, 2, 3),
    (0, 2, 4),
    (0, 2, 5),
    (0, 3, 4),
    (0, 3, 5),
    (0, 4, 5),
    (1, 2, 3),
    (1, 2, 4),
    (1, 2, 5),
    (1, 3, 4),
    (1, 3, 5),
    (1, 4, 5),
    (2, 3, 4),
    (2, 3, 5),
    (2, 4, 5),
    (3, 4, 5)] : Vector Triple 20).get

/-- Every increasing selection occurs in the table. -/
theorem covers : ∀ i j k : Fin 6, i < j → j < k → ∃ t, triples t = (i, j, k) := by
  decide +kernel

/-- Entries of the symmetric Tao matrix as exponents modulo three. -/
def exponents : Fin 6 → Fin 6 → Nat :=
  fun i j => ((#v[#v[0, 0, 0, 0, 0, 0],
    #v[0, 0, 1, 1, 2, 2],
    #v[0, 1, 0, 2, 2, 1],
    #v[0, 1, 2, 0, 1, 2],
    #v[0, 2, 2, 1, 0, 1],
    #v[0, 2, 1, 2, 1, 0]] : Vector (Vector Nat 6) 6).get i).get j

/-- The three possible unit values in the basis 1, ω with ω² = −1 − ω. -/
def unit (n : Nat) : Int × Int :=
  match n % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

/-- One term of the Leibniz formula. -/
def term (r : Triple) (i j k : Fin 6) : Int × Int :=
  unit (exponents r.1 i + exponents r.2.1 j + exponents r.2.2 k)

/-- Alternating sum of the six terms of the selected minor. -/
def minor (r c : Triple) : Int × Int :=
  let i := c.1
  let j := c.2.1
  let k := c.2.2
  let a := term r i j k
  let b := term r j k i
  let d := term r k i j
  let e := term r i k j
  let f := term r j i k
  let g := term r k j i
  (a.1 + b.1 + d.1 - e.1 - f.1 - g.1, a.2 + b.2 + d.2 - e.2 - f.2 - g.2)

/-- Eisenstein squared norm in integer coordinates. -/
def normSq (x : Int × Int) : Int := x.1 * x.1 - x.1 * x.2 + x.2 * x.2

/-- The 400 squared norms take values in the two-element set {9, 27}. -/
theorem norm_table : ∀ i j : Fin 20,
    normSq (minor (triples i) (triples j)) = 9 ∨
    normSq (minor (triples i) (triples j)) = 27 := by
  decide +kernel

end Certificates.MUB.TaoMinors
