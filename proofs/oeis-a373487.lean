import OMAStatements.S_oeis_a373487

-- Credit: @lee-pedri
-- Source: https://oeis.org/A380527 and https://oeis.org/A373487
-- The transformed number 1274191 also appears in https://oeis.org/A401230.
-- Adapted from the finite cutoff argument on main (#326366, following #187584).
-- Use different primes: the only nonzero digits are 1 at 79 and 2 at 127.
-- Thus the exponential is 79 * 127² and its derivative is 127 * 285.
open OMA.S_oeis_a373487 Finset

private def k := primorial 78 + 2 * primorial 126

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  refine (show ¬ digit 127 k ≤ 1 by decide +kernel) (h k ?_ 127 (by decide))
  rw [a327860, primorialExp, ← prod_subset (filter_subset_filter _ (range_mono (show 128 ≤ k + 2 by decide +kernel)))]
  · decide +kernel
  · intro p hp hn
    have b : k < primorial 127 := by decide +kernel
    simp [digit, Nat.div_eq_of_lt (b.trans_le (primorial_mono (show 127 ≤ p - 1 by grind)))]
