module

import Certificates.MUB.TaoMinors

open Certificates.MUB.TaoMinors

set_option autoImplicit false
set_option warningAsError true

example (a b c x y z : Fin 6) (ab : a < b) (bc : b < c) (xy : x < y) (yz : y < z) :
    normSq (minor (a, b, c) (x, y, z)) ≠ 0 := by
  obtain ⟨i, hi⟩ := covers a b c ab bc
  obtain ⟨j, hj⟩ := covers x y z xy yz
  have h := norm_table i j
  rw [hi, hj] at h
  rcases h with h | h <;> rw [h] <;> decide

#print axioms Certificates.MUB.TaoMinors.covers
#print axioms Certificates.MUB.TaoMinors.norm_table
