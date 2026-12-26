import FibObstruction

open FibRoot Polynomial Finset

example (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)).eval a ≠ 0 :=
  FibRoot.no_integer_root m hm a

#check FibRoot.no_integer_root
#print axioms FibRoot.two_rows
#print axioms FibRoot.Q_step
#print axioms FibRoot.lucas_collision
#print axioms FibRoot.prime_restriction
#print axioms FibRoot.no_integer_root
