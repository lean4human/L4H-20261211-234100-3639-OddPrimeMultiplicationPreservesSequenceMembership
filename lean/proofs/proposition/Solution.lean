import Target

private def A319927.nonunitary (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => 1 < Nat.gcd d (n / d))

private def A319927.oddSum (n : ℕ) : ℕ :=
  ((A319927.nonunitary n).filter (fun d => d % 2 = 1)).sum (fun d => d ^ 2)

private def A319927.totalSum (n : ℕ) : ℕ :=
  (A319927.nonunitary n).sum (fun d => d ^ 2)

private def A319927.divisorGrid (k : ℕ) : Finset ℕ :=
  ((Finset.range 11).product (Finset.range (k + 1))).image
    (fun p => 2 ^ p.1 * 3 ^ p.2)

private theorem A319927.divisors_eq_grid (k : ℕ) :
    Nat.divisors (2 ^ 10 * 3 ^ k) = A319927.divisorGrid k := by
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have hn : 2 ^ 10 * 3 ^ k ≠ (0 : ℕ) := by positivity
  ext d
  rw [Nat.mem_divisors, and_iff_left hn, A319927.divisorGrid, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow h2).mp ha
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow h3).mp hb
    exact ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    have h := Finset.mem_product.mp hij
    have hi : i < 11 := Finset.mem_range.mp h.1
    have hj : j < k + 1 := Finset.mem_range.mp h.2
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 3 (by omega))

private theorem A319927.oddSum_eq (k : ℕ) :
    A319927.oddSum (2 ^ 10 * 3 ^ k) =
      ((A319927.divisorGrid k).filter
        (fun d => 1 < Nat.gcd d (2 ^ 10 * 3 ^ k / d) ∧ d % 2 = 1)).sum
          (fun d => d ^ 2) := by
  rw [A319927.oddSum, A319927.nonunitary, A319927.divisors_eq_grid, Finset.filter_filter]

private theorem A319927.totalSum_eq (k : ℕ) :
    A319927.totalSum (2 ^ 10 * 3 ^ k) =
      ((A319927.divisorGrid k).filter
        (fun d => 1 < Nat.gcd d (2 ^ 10 * 3 ^ k / d))).sum (fun d => d ^ 2) := by
  rw [A319927.totalSum, A319927.nonunitary, A319927.divisors_eq_grid]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change ∀ m q : ℕ,
    (0 < m ∧ 0 < A319927.oddSum m ∧ A319927.oddSum m ∣ A319927.totalSum m) →
    Nat.Prime q → q % 2 = 1 →
      (0 < q * m ∧ 0 < A319927.oddSum (q * m) ∧
        A319927.oddSum (q * m) ∣ A319927.totalSum (q * m)) at h
  have hMember : 0 < 2 ^ 10 * 3 ^ (3 : ℕ) ∧
      0 < A319927.oddSum (2 ^ 10 * 3 ^ 3) ∧
      A319927.oddSum (2 ^ 10 * 3 ^ 3) ∣ A319927.totalSum (2 ^ 10 * 3 ^ 3) := by
    rw [A319927.oddSum_eq, A319927.totalSum_eq]
    decide
  have hFails : ¬ A319927.oddSum (2 ^ 10 * 3 ^ 4) ∣
      A319927.totalSum (2 ^ 10 * 3 ^ 4) := by
    rw [A319927.oddSum_eq, A319927.totalSum_eq]
    decide
  exact hFails (h 27648 3 hMember (by decide) (by decide)).2.2
