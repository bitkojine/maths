import Mathlib.Data.Real.Sqrt

namespace ElementarySqrtTwo

/-- A square with remainder zero modulo two has a base of the form `2 * k`. -/
private theorem twice_of_square_mod_two {n : ℕ} (h : (n * n) % 2 = 0) :
    ∃ k : ℕ, n = 2 * k := by
  have remainder_zero : n % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with hz | ho
    · exact hz
    · have odd_square : (n * n) % 2 = 1 := by
        rw [Nat.mul_mod, ho]
      rw [odd_square] at h
      exact False.elim (Nat.one_ne_zero h)
  refine ⟨n / 2, ?_⟩
  have division := Nat.mod_add_div n 2
  rw [remainder_zero, Nat.zero_add] at division
  exact division.symm

/-- In an equation `a * a = 2 * (b * b)`, both `a` and `b` are multiples of two. -/
private theorem two_dvd_both {a b : ℕ} (h : a * a = 2 * (b * b)) :
    2 ∣ a ∧ 2 ∣ b := by
  have square_a_mod : (a * a) % 2 = 0 := by
    rw [h, Nat.mul_mod_right]
  obtain ⟨k, hk⟩ := twice_of_square_mod_two square_a_mod
  have doubled : 2 * (2 * (k * k)) = 2 * (b * b) := calc
    2 * (2 * (k * k)) = 2 * (k * (2 * k)) :=
      congrArg (fun x : ℕ => 2 * x) (Nat.mul_left_comm 2 k k)
    _ = (2 * k) * (2 * k) := (Nat.mul_assoc 2 k (2 * k)).symm
    _ = a * a := by rw [← hk]
    _ = 2 * (b * b) := h
  have square_b : b * b = 2 * (k * k) :=
    (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two doubled).symm
  have square_b_mod : (b * b) % 2 = 0 := by
    rw [square_b, Nat.mul_mod_right]
  obtain ⟨l, hl⟩ := twice_of_square_mod_two square_b_mod
  exact ⟨⟨k, hk⟩, ⟨l, hl⟩⟩

/-- The real square root of two is irrational, by parity of a reduced fraction. -/
theorem sqrt_two_irrational : ¬ ∃ q : ℚ, (q : ℝ) = Real.sqrt 2 := by
  rintro ⟨q, hq⟩
  have sqrt_square : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt zero_le_two
  have den_nz : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [Rat.cast_def] at hq
  have num_eq : (q.num : ℝ) = Real.sqrt 2 * (q.den : ℝ) :=
    (div_eq_iff den_nz).mp hq
  have int_square : q.num * q.num = (2 : ℤ) * ((q.den : ℤ) * (q.den : ℤ)) := by
    have real_square : (q.num : ℝ) * (q.num : ℝ) = 2 * ((q.den : ℝ) * (q.den : ℝ)) := calc
      (q.num : ℝ) * (q.num : ℝ) =
          (Real.sqrt 2 * (q.den : ℝ)) * (Real.sqrt 2 * (q.den : ℝ)) := by rw [num_eq]
      _ = (Real.sqrt 2 * Real.sqrt 2) * ((q.den : ℝ) * (q.den : ℝ)) :=
        mul_mul_mul_comm _ _ _ _
      _ = 2 * ((q.den : ℝ) * (q.den : ℝ)) := by rw [sqrt_square]
    apply Int.cast_injective (α := ℝ)
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using real_square
  -- Taking absolute values puts the integer equation into natural numbers.
  have nat_square : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    simpa only [Int.natAbs_mul, Int.natAbs_ofNat] using congrArg Int.natAbs int_square
  obtain ⟨num_even, den_even⟩ := two_dvd_both nat_square
  have common : 2 ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd num_even den_even
  have gcd_one : q.num.natAbs.gcd q.den = 1 := q.reduced
  rw [gcd_one] at common
  have two_le_one : (2 : ℕ) ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one common
  exact Nat.not_add_one_le_self 1 two_le_one

end ElementarySqrtTwo

#print axioms ElementarySqrtTwo.sqrt_two_irrational
