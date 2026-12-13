import OMAReductions.R_OeisA5258_conjecture_R3
import Mathlib

/-!
Proof of `OeisA5258.conjecture.R3.H1`: for every `b ≥ 1`, there is a prime `p`
with `2 ^ b * 3 < p ≤ 2 ^ b * 4`.

For `1 ≤ b ≤ 17`, we supply explicit primes. For `b ≥ 18`, we prove Chebyshev's
30-combination inequalities
  `ψ n - ψ (n / 6) ≤ A n ≤ ψ n`
where `A n = T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)` and
`T n = ∑ m ∈ Icc 1 n, log m`, deduce elementary bounds on `T n` and `A n`,
establish `ψ n ≤ (116 / 100) * n + 2800` by strong induction, and show
`θ (3 * 2 ^ b) < θ (4 * 2 ^ b)` for all `b ≥ 18`.
-/

open Finset Real ArithmeticFunction Chebyshev

private noncomputable def chebT (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 n, Real.log (m : ℝ)

private noncomputable def chebA (n : ℕ) : ℝ :=
  chebT n - chebT (n / 2) - chebT (n / 3) - chebT (n / 5) + chebT (n / 30)

private lemma chebT_zero : chebT 0 = 0 := by
  simp [chebT]

private lemma chebT_one : chebT 1 = 0 := by
  simp [chebT]

private lemma chebT_succ (n : ℕ) : chebT (n + 1) = chebT n + Real.log ((n + 1 : ℕ) : ℝ) := by
  unfold chebT
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma chebT_eq_sum_vonMangoldt (n : ℕ) :
    chebT n = ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d := by
  unfold chebT
  have h1 : ∑ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, Λ d := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [h1]
  have h2 : ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, Λ d =
      ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ m then Λ d else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, hm0⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨hdpos, le_trans hdle hmn⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hset : (Icc 1 n).filter (fun m => d ∣ m) = (Icc 1 (n / d)).image (fun k => d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hmn)
    · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le (by omega)).mp hkd
        linarith
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0))]
  simp

private lemma chebT_div_eq_sum (n k : ℕ) :
    chebT (n / k) = ∑ d ∈ Icc 1 n, ((n / (k * d) : ℕ) : ℝ) * Λ d := by
  rw [chebT_eq_sum_vonMangoldt (n / k)]
  have hsub : Icc 1 (n / k) ⊆ Icc 1 n := Finset.Icc_subset_Icc_right (Nat.div_le_self n k)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul]
  · intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hgt : n / k < d := by omega
    have hzero : n / (k * d) = 0 := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hgt
    simp [hzero]

private def chebG (u : ℕ) : ℤ :=
  (u : ℤ) - (u / 2 : ℕ) - (u / 3 : ℕ) - (u / 5 : ℕ) + (u / 30 : ℕ)

private lemma chebG_mod30 (u : ℕ) : chebG u = chebG (u % 30) := by
  unfold chebG
  omega

private lemma chebG_bounds (u : ℕ) : 0 ≤ chebG u ∧ chebG u ≤ 1 := by
  rw [chebG_mod30]
  have hlt : u % 30 < 30 := Nat.mod_lt u (by decide)
  set r := u % 30
  interval_cases r <;> unfold chebG <;> norm_num

private lemma chebG_eq_one {u : ℕ} (h1 : 1 ≤ u) (h5 : u ≤ 5) : chebG u = 1 := by
  interval_cases u <;> unfold chebG <;> norm_num

private lemma chebA_eq_sum (n : ℕ) :
    chebA n = ∑ d ∈ Icc 1 n, ((chebG (n / d) : ℤ) : ℝ) * Λ d := by
  unfold chebA
  rw [chebT_eq_sum_vonMangoldt n, chebT_div_eq_sum n 2,
    chebT_div_eq_sum n 3, chebT_div_eq_sum n 5,
    chebT_div_eq_sum n 30]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h2 : n / (2 * d) = (n / d) / 2 := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have h3 : n / (3 * d) = (n / d) / 3 := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have h5 : n / (5 * d) = (n / d) / 5 := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have h30 : n / (30 * d) = (n / d) / 30 := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
  rw [h2, h3, h5, h30]
  unfold chebG
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma psi_nat_eq_sum_Icc (n : ℕ) : ψ (n : ℝ) = ∑ d ∈ Icc 1 n, Λ d := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  rfl

private lemma chebA_le_psi (n : ℕ) : chebA n ≤ ψ (n : ℝ) := by
  rw [chebA_eq_sum, psi_nat_eq_sum_Icc]
  refine Finset.sum_le_sum fun d _ => ?_
  have hg : ((chebG (n / d) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (chebG_bounds (n / d)).2
  have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma psi_sub_psi_div6_le_chebA (n : ℕ) :
    ψ (n : ℝ) - ψ ((n / 6 : ℕ) : ℝ) ≤ chebA n := by
  rw [chebA_eq_sum, psi_nat_eq_sum_Icc, psi_nat_eq_sum_Icc]
  have hsub : Icc 1 (n / 6) ⊆ Icc 1 n := Finset.Icc_subset_Icc_right (Nat.div_le_self n 6)
  have hdiff : (∑ d ∈ Icc 1 n, Λ d) - (∑ d ∈ Icc 1 (n / 6), Λ d) =
      ∑ d ∈ (Icc 1 n).filter (fun d => n / 6 < d), Λ d := by
    have hsplit : ∑ d ∈ Icc 1 n, Λ d =
        (∑ d ∈ (Icc 1 n).filter (fun d => n / 6 < d), Λ d) +
        (∑ d ∈ (Icc 1 n).filter (fun d => ¬ n / 6 < d), Λ d) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hfilt : (Icc 1 n).filter (fun d => ¬ n / 6 < d) = Icc 1 (n / 6) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt] at hsplit
    linarith
  rw [hdiff]
  calc
    ∑ d ∈ (Icc 1 n).filter (fun d => n / 6 < d), Λ d
        = ∑ d ∈ (Icc 1 n).filter (fun d => n / 6 < d), ((chebG (n / d) : ℤ) : ℝ) * Λ d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have h5 : n / d ≤ 5 := by
            by_contra h6
            have h6' : 6 ≤ n / d := by omega
            have hmul : 6 * d ≤ n := by
              have := (Nat.le_div_iff_mul_le (by omega)).mp h6'
              linarith
            have : d ≤ n / 6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
            omega
          rw [chebG_eq_one h1 h5]
          norm_num
    _ ≤ ∑ d ∈ Icc 1 n, ((chebG (n / d) : ℤ) : ℝ) * Λ d := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro d _ _
          have hg : (0 : ℝ) ≤ ((chebG (n / d) : ℤ) : ℝ) := by
            exact_mod_cast (chebG_bounds (n / d)).1
          exact mul_nonneg hg ArithmeticFunction.vonMangoldt_nonneg

private lemma mul_log_sub_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * Real.log x - x ≤ y * Real.log y - y := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
  rw [Real.log_div hxpos.ne' hypos.ne'] at hlog
  have h1 : y * (Real.log y - Real.log x) ≥ y - x := by
    have hmul := mul_le_mul_of_nonneg_left hlog hypos.le
    have hsimp : y * (x / y - 1) = x - y := by field_simp
    linarith
  have h2 : 0 ≤ (y - x) * Real.log x := mul_nonneg (by linarith) (Real.log_nonneg hx)
  nlinarith

private lemma chebT_step_lower (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log ((n + 1 : ℕ) : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
  rw [Real.log_div hn1pos.ne' hnpos.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hnpos.le
  have hsimp : (n : ℝ) * (((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1) = 1 := by
    push_cast; field_simp; ring
  rw [hsimp] at hmul
  push_cast at hmul ⊢
  linarith

private lemma chebT_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ chebT n ∧
    chebT n ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [chebT_one]
  | succ k hk ih =>
    rw [chebT_succ]
    refine ⟨?_, ?_⟩
    · linarith [ih.1, chebT_step_lower k hk]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hk1pos.le
      have hsimp : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
        push_cast; field_simp; ring
      rw [hsimp] at hmul
      push_cast at hmul ⊢
      linarith [ih.2]

private lemma chebT_div_bounds (n d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    ((n : ℝ) / (d : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) -
        Real.log ((n + 1 : ℕ) : ℝ) + 1 ≤ chebT (n / d) ∧
    chebT (n / d) ≤
      ((n : ℝ) / (d : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) +
        Real.log ((n + 1 : ℕ) : ℝ) + 1 := by
  set k := n / d with hkdef
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkn : k ≤ n := Nat.div_le_self n d
  have hkd_le : (k : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
    exact_mod_cast Nat.div_mul_le_self n d
  have hkd_lt : (n : ℝ) / (d : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
    have hlt : n < (k + 1) * d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n (by omega : 0 < d)
      nlinarith
    exact_mod_cast hlt.le
  have hx1 : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := le_trans (by exact_mod_cast hk1) hkd_le
  have hTb := chebT_bounds k hk1
  refine ⟨?_, ?_⟩
  · have hm : ((n : ℝ) / (d : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) :=
      mul_log_sub_mono hx1 hkd_lt
    have hstep := chebT_step_lower k hk1
    have hlogle : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hkn)
    linarith [hTb.1]
  · have hm : (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤
        ((n : ℝ) / (d : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) :=
      mul_log_sub_mono (by exact_mod_cast hk1) hkd_le
    have hlogle : Real.log (k : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_trans hkn (Nat.le_succ n))
    linarith [hTb.2]

private lemma cheb_main_ident (x : ℝ) (hx : 0 < x) :
    (x * Real.log x - x) -
    ((x / 2) * Real.log (x / 2) - x / 2) -
    ((x / 3) * Real.log (x / 3) - x / 3) -
    ((x / 5) * Real.log (x / 5) - x / 5) +
    ((x / 30) * Real.log (x / 30) - x / 30) =
    (x / 30) * Real.log (1007769600000 : ℝ) := by
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hC : Real.log (1007769600000 : ℝ) = 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by
    rw [show (1007769600000 : ℝ) = 2 ^ 14 * 3 ^ 9 * 5 ^ 5 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [h30, hC]
  ring

private lemma log_C0_bounds :
    (55 / 2 : ℝ) ≤ Real.log (1007769600000 : ℝ) ∧
    Real.log (1007769600000 : ℝ) ≤ 28 := by
  have he_lo : (271 / 100 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (272 / 100 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  refine ⟨?_, ?_⟩
  · have h1 : Real.exp (55 : ℝ) < (1007769600000 : ℝ) ^ 2 := by
      have hexp : Real.exp (55 : ℝ) = (Real.exp 1) ^ 55 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp]
      calc
        (Real.exp 1) ^ 55 < ((272 / 100 : ℝ)) ^ 55 := by
          gcongr
        _ < (1007769600000 : ℝ) ^ 2 := by norm_num
    have h2 : (55 : ℝ) ≤ Real.log ((1007769600000 : ℝ) ^ 2) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact h1.le
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  · have h1 : (1007769600000 : ℝ) < Real.exp (28 : ℝ) := by
      have hexp : Real.exp (28 : ℝ) = (Real.exp 1) ^ 28 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp]
      calc
        (1007769600000 : ℝ) < ((271 / 100 : ℝ)) ^ 28 := by norm_num
        _ < (Real.exp 1) ^ 28 := by gcongr
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact h1.le

private lemma chebA_bounds (n : ℕ) (hn : 30 ≤ n) :
    (11 / 12 : ℝ) * (n : ℝ) - 4 * Real.log ((n + 1 : ℕ) : ℝ) - 1 ≤ chebA n ∧
    chebA n ≤ (14 / 15 : ℝ) * (n : ℝ) + 5 * Real.log ((n + 1 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := chebT_bounds n hn1
  have h2 := chebT_div_bounds n 2 (by decide) (by omega)
  have h3 := chebT_div_bounds n 3 (by decide) (by omega)
  have h5 := chebT_div_bounds n 5 (by decide) (by omega)
  have h30 := chebT_div_bounds n 30 (by decide) (by omega)
  have hid := cheb_main_ident (n : ℝ) (by positivity)
  have hC := log_C0_bounds
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hlogn : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
  unfold chebA
  refine ⟨?_, ?_⟩
  · have hlo : (11 / 12 : ℝ) * (n : ℝ) ≤ ((n : ℝ) / 30) * Real.log (1007769600000 : ℝ) := by
      nlinarith [hC.1]
    linarith [h1.1, h2.2, h3.2, h5.2, h30.1]
  · have hhi : ((n : ℝ) / 30) * Real.log (1007769600000 : ℝ) ≤ (14 / 15 : ℝ) * (n : ℝ) := by
      nlinarith [hC.2]
    linarith [h1.2, h2.1, h3.1, h5.1, h30.2]

private lemma log_two_lt_one : Real.log (2 : ℝ) ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private lemma log_four_le : Real.log (4 : ℝ) ≤ 7 / 5 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (4 : ℝ) ^ 5 < Real.exp (7 : ℝ) := by
    have hexp : Real.exp (7 : ℝ) = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp]
    calc
      (4 : ℝ) ^ 5 < ((271 / 100 : ℝ)) ^ 7 := by norm_num
      _ < (Real.exp 1) ^ 7 := by gcongr
  have h2 : Real.log ((4 : ℝ) ^ 5) ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact h1.le
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

private lemma log_500_le : Real.log (500 : ℝ) ≤ 7 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : Real.exp (7 : ℝ) = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  calc
    (500 : ℝ) ≤ ((271 / 100 : ℝ)) ^ 7 := by norm_num
    _ ≤ (Real.exp 1) ^ 7 := by gcongr

private lemma log_1500_le : Real.log (1500 : ℝ) ≤ 8 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : Real.exp (8 : ℝ) = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  calc
    (1500 : ℝ) ≤ ((271 / 100 : ℝ)) ^ 8 := by norm_num
    _ ≤ (Real.exp 1) ^ 8 := by gcongr

private lemma psi_upper (n : ℕ) : ψ (n : ℝ) ≤ (116 / 100 : ℝ) * (n : ℝ) + 2800 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 1500
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hle := Chebyshev.psi_le hn1
      have hsq : Real.sqrt (n : ℝ) ≤ 39 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : (n : ℝ) ≤ 1500 := by exact_mod_cast hsmall.le
        linarith
      have hlg : Real.log (n : ℝ) ≤ 8 := by
        have : Real.log (n : ℝ) ≤ Real.log (1500 : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hsmall.le)
        linarith [log_1500_le]
      have hlg0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hsq0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hnle : (n : ℝ) ≤ 1500 := by exact_mod_cast hsmall.le
      have h1 : Real.log 4 * (n : ℝ) ≤ (7 / 5 : ℝ) * (n : ℝ) := by nlinarith [log_four_le]
      have h2 : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * 39 * 8 := by nlinarith
      linarith
    · have hge : 1500 ≤ n := by omega
      have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
      have hprev := ih (n / 6) hlt
      have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self n 6
      have hA := (chebA_bounds n (by omega)).2
      have hstep := psi_sub_psi_div6_le_chebA n
      have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ 6 + ((n + 1 : ℕ) : ℝ) / 500 := by
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 500 := by positivity
        have h := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by norm_num)] at h
        linarith [log_500_le]
      have hnreal : (1500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hA hlog
      linarith

private lemma nat_gap_aux (b : ℕ) (hb : 18 ≤ b) :
    75 * (4 * 2 ^ ((b + 1) / 2) * (b + 2) + 4 * (b + 3) + 2801) < 14 * 2 ^ b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h18 : b = 18
    · subst h18; norm_num
    by_cases h19 : b = 19
    · subst h19; norm_num
    have hge20 : 20 ≤ b := by omega
    have hprev := ih (b - 2) (by omega) (by omega)
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      conv_lhs => rw [show b = (b - 2) + 2 by omega]
      rw [pow_add]; ring
    have hhalf : 2 ^ ((b + 1) / 2) = 2 * 2 ^ ((b - 2 + 1) / 2) := by
      conv_lhs => rw [show (b + 1) / 2 = (b - 2 + 1) / 2 + 1 by omega]
      rw [pow_succ]; ring
    rw [hpow, hhalf]
    set p := 2 ^ ((b - 2 + 1) / 2)
    set q := 2 ^ (b - 2)
    have hp : 1 ≤ p := Nat.one_le_two_pow
    have hlin : 4 * (2 * p) * (b + 2) ≤ 4 * (4 * p * (b - 2 + 2)) := by
      have : 2 * (b + 2) ≤ 4 * (b - 2 + 2) := by omega
      nlinarith
    have hrest : 4 * (b + 3) + 2801 ≤ 4 * (4 * (b - 2 + 3) + 2801) := by omega
    nlinarith

private lemma exists_prime_of_theta_lt {a b : ℕ} (hab : a ≤ b)
    (hlt : θ (a : ℝ) < θ (b : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra hnone
  push Not at hnone
  have heq : θ (a : ℝ) = θ (b : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpa⟩, hp⟩
      exact ⟨⟨hp0, le_trans hpa hab⟩, hp⟩
    · rintro ⟨⟨hp0, hpb⟩, hp⟩
      refine ⟨⟨hp0, ?_⟩, hp⟩
      by_contra hgt
      exact not_lt_of_ge hpb (hnone p hp (by omega))
  linarith

private lemma large_b_prime (b : ℕ) (hb : 18 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ 2 ^ b * 3 < p ∧ p ≤ 2 ^ b * 4 := by
  set m := 2 ^ b with hmdef
  have h30 : 30 ≤ 4 * m := by
    have : 2 ^ 18 ≤ m := Nat.pow_le_pow_right (by decide) hb
    omega
  have hth_lo : (11 / 12 : ℝ) * ((4 * m : ℕ) : ℝ) - 4 * Real.log ((4 * m + 1 : ℕ) : ℝ) - 1 -
      2 * Real.sqrt ((4 * m : ℕ) : ℝ) * Real.log ((4 * m : ℕ) : ℝ) ≤ θ ((4 * m : ℕ) : ℝ) := by
    have h1 := chebA_le_psi (4 * m)
    have h2 := (chebA_bounds (4 * m) h30).1
    have h3 := Chebyshev.psi_sub_theta_le (x := ((4 * m : ℕ) : ℝ)) (by
      have : 1 ≤ 4 * m := by omega
      exact_mod_cast this)
    linarith
  have hth_hi : θ ((3 * m : ℕ) : ℝ) ≤ (116 / 100 : ℝ) * ((3 * m : ℕ) : ℝ) + 2800 := by
    exact le_trans (Chebyshev.theta_le_psi _) (psi_upper (3 * m))
  have hsqrt : Real.sqrt ((4 * m : ℕ) : ℝ) ≤ 2 * ((2 ^ ((b + 1) / 2) : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : 4 * 2 ^ b ≤ 4 * (2 ^ ((b + 1) / 2)) ^ 2 := by
      rw [← pow_mul]
      have hexp : b ≤ ((b + 1) / 2) * 2 := by omega
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hexp)
    have hcast : ((4 * m : ℕ) : ℝ) ≤ (2 * ((2 ^ ((b + 1) / 2) : ℕ) : ℝ)) ^ 2 := by
      have : (4 * m : ℕ) ≤ 4 * (2 ^ ((b + 1) / 2)) ^ 2 := by simpa [hmdef] using hsq
      have h' : ((4 * m : ℕ) : ℝ) ≤ ((4 * (2 ^ ((b + 1) / 2)) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    exact hcast
  have hlog4m : Real.log ((4 * m : ℕ) : ℝ) ≤ (b + 2 : ℝ) := by
    have h4m : ((4 * m : ℕ) : ℝ) = (2 : ℝ) ^ (b + 2) := by
      rw [hmdef]; push_cast; rw [pow_add]; ring
    rw [h4m, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := log_two_lt_one
    have hb2 : (0 : ℝ) ≤ (b + 2 : ℝ) := by positivity
    push_cast
    nlinarith
  have hlog4m1 : Real.log ((4 * m + 1 : ℕ) : ℝ) ≤ (b + 3 : ℝ) := by
    have hle : ((4 * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b + 3) := by
      have : 4 * m + 1 ≤ 8 * m := by omega
      have h' : ((4 * m + 1 : ℕ) : ℝ) ≤ ((8 * m : ℕ) : ℝ) := by exact_mod_cast this
      have h8 : ((8 * m : ℕ) : ℝ) = (2 : ℝ) ^ (b + 3) := by
        rw [hmdef]; push_cast; rw [pow_add]; ring
      linarith
    have h1 : Real.log ((4 * m + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (b + 3)) :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ 1 := log_two_lt_one
    have hb3 : (0 : ℝ) ≤ (b + 3 : ℝ) := by positivity
    have hcast : ((b + 3 : ℕ) : ℝ) = (b : ℝ) + 3 := by push_cast; rfl
    rw [hcast] at h1
    nlinarith
  have hlog0 : 0 ≤ Real.log ((4 * m : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ 4 * m := by omega
    exact_mod_cast this
  have hprod : 2 * Real.sqrt ((4 * m : ℕ) : ℝ) * Real.log ((4 * m : ℕ) : ℝ) ≤
      4 * ((2 ^ ((b + 1) / 2) : ℕ) : ℝ) * (b + 2 : ℝ) := by
    have hsq0 : 0 ≤ Real.sqrt ((4 * m : ℕ) : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hgap : (75 : ℝ) * (4 * ((2 ^ ((b + 1) / 2) : ℕ) : ℝ) * (b + 2 : ℝ) +
      4 * (b + 3 : ℝ) + 2801) < 14 * (m : ℝ) := by
    have hn := nat_gap_aux b hb
    have h' : ((75 * (4 * 2 ^ ((b + 1) / 2) * (b + 2) + 4 * (b + 3) + 2801) : ℕ) : ℝ) <
        ((14 * 2 ^ b : ℕ) : ℝ) := by exact_mod_cast hn
    rw [hmdef]
    push_cast at h' ⊢
    linarith
  have hlt : θ ((3 * m : ℕ) : ℝ) < θ ((4 * m : ℕ) : ℝ) := by
    have hc4 : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; rfl
    have hc3 : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; rfl
    have hlo' : (11 / 12 : ℝ) * (4 * (m : ℝ)) - 4 * Real.log ((4 * m + 1 : ℕ) : ℝ) - 1 -
        2 * Real.sqrt ((4 * m : ℕ) : ℝ) * Real.log ((4 * m : ℕ) : ℝ) ≤ θ ((4 * m : ℕ) : ℝ) := by
      rwa [← hc4]
    have hhi' : θ ((3 * m : ℕ) : ℝ) ≤ (116 / 100 : ℝ) * (3 * (m : ℝ)) + 2800 := by
      rwa [← hc3]
    linarith
  obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_of_theta_lt (by omega : 3 * m ≤ 4 * m) hlt
  exact ⟨p, hp, by rw [mul_comm]; exact hlo, by rw [mul_comm]; exact hhi⟩

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R3.H1 := by
  intro b hb
  by_cases h18 : 18 ≤ b
  · exact large_b_prime b h18
  · interval_cases b
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3079, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨6151, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨12289, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨24593, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨49157, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨98317, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨196613, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨393241, by norm_num, by norm_num, by norm_num⟩
