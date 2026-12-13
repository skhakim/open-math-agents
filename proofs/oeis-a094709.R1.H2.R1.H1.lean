import OMAReductions.R_oeis_a094709_R1_H2_R1
import Mathlib

/-!
Proof of `oeis-a094709.R1.H2.R1.H1`: for `n ∈ {4, 5, 6}`, there exists
`k < primorial n` such that `primorial n - k` and `primorial n + k` are both prime.
Explicit witnesses:
- `n = 4`: `primorial 4 = 210`, `k = 13` (`197` and `223` are prime).
- `n = 5`: `primorial 5 = 2310`, `k = 1` (`2309` and `2311` are prime).
- `n = 6`: `primorial 6 = 30030`, `k = 17` (`30013` and `30047` are prime).
-/

private theorem nth_prime_eq (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  simpa [hc] using Nat.nth_count hp

private theorem primorial_4_eq : OMA.S_oeis_a094709.primorial 4 = 210 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq 0 2 (by decide) (by decide +kernel)
  have h1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq 1 3 (by decide) (by decide +kernel)
  have h2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq 2 5 (by decide) (by decide +kernel)
  have h3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq 3 7 (by decide) (by decide +kernel)
  unfold OMA.S_oeis_a094709.primorial
  simp [Finset.prod_range_succ, h0, h1, h2, h3]

private theorem primorial_5_eq : OMA.S_oeis_a094709.primorial 5 = 2310 := by
  have h4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq 4 11 (by decide) (by decide +kernel)
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ]
  change OMA.S_oeis_a094709.primorial 4 * Nat.nth Nat.Prime 4 = 2310
  rw [primorial_4_eq, h4]

private theorem primorial_6_eq : OMA.S_oeis_a094709.primorial 6 = 30030 := by
  have h5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq 5 13 (by decide) (by decide +kernel)
  unfold OMA.S_oeis_a094709.primorial
  rw [Finset.prod_range_succ]
  change OMA.S_oeis_a094709.primorial 5 * Nat.nth Nat.Prime 5 = 30030
  rw [primorial_5_eq, h5]

theorem OMA.solution : OMA.R_oeis_a094709_R1_H2_R1.H1 := by
  intro n hgt hle
  interval_cases n
  · refine ⟨13, ?_, ?_, ?_⟩
    · rw [primorial_4_eq]; decide
    · rw [primorial_4_eq]; norm_num
    · rw [primorial_4_eq]; norm_num
  · refine ⟨1, ?_, ?_, ?_⟩
    · rw [primorial_5_eq]; decide
    · rw [primorial_5_eq]; norm_num
    · rw [primorial_5_eq]; norm_num
  · refine ⟨17, ?_, ?_, ?_⟩
    · rw [primorial_6_eq]; decide
    · rw [primorial_6_eq]; norm_num
    · rw [primorial_6_eq]; norm_num
