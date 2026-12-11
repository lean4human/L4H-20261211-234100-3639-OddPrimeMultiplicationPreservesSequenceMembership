import Mathlib

def wishpool_target_prop : Prop :=
  let member : ℕ → Prop := fun n =>
    let nonunitaryDivisors := n.divisors.filter (fun d => 1 < Nat.gcd d (n / d))
    let oddSquareSum := (nonunitaryDivisors.filter (fun d => d % 2 = 1)).sum (fun d => d ^ 2)
    let squareSum := nonunitaryDivisors.sum (fun d => d ^ 2)
    0 < n ∧ 0 < oddSquareSum ∧ oddSquareSum ∣ squareSum
  ∀ m q : ℕ, member m → Nat.Prime q → q % 2 = 1 → member (q * m)
