import OMAReductions.R_oeis_a250070_R1_H1_R1
import Mathlib

/-!
Proof of `oeis-a250070.R1.H1.R1.H1`:
If `k = 2^a * (p^m * q)` (`3 ≤ p < q` primes, `m ≥ 1`, `2^(a+1) < p^m * q`) is a least term
`IsTerm n k` with `n ≥ 1`, then `SinglePart k` holds.

If `width k j₀ = 0` for some `1 ≤ j₀ ≤ rowLen k`, then every divisor `d ∣ u = p^m * q` with
`d ≤ j₀` also satisfies `2^(a+1) * d ≤ j₀`. Since `j₀ < u`, either:
- `2^(a+1) < p`, in which case at most one divisor of each chain `p^i` and `p^i * q` is active at
  any leg `j`, so `n ≤ 2`, contradicting `2^(a+1) < u` via `small_shape` and `unimodal_iff`; or
- `2^(a+1) * p^m ≤ j₀ < q`, in which case the two chains have disjoint active leg intervals and
  each contributes at most `W = #{i ≤ m : p^i < 2^(a+1)}`, so `n ≤ W`, giving `3^(n-1) ≤ p^(n-1) < 2^(a+1)`.
  Taking `b = Nat.log 2 (3^(n-1))` gives `K = 2^b * 3^(n-1) < k` with `HasMaxWidth K n` by
  `WidthUnimodal.unimodal_max`, contradicting minimality of `k`.
-/

open OMA.S_oeis_a250070 WidthUnimodal OMA.R_oeis_a250070_R1

private lemma width_eq_active_divisors {a u : ℕ} (hu : Odd u) (j : ℕ) :
    width (2 ^ a * u) j =
      ((u.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (a + 1) * d)).card : ℤ) := by
  have hu0 : 0 < u := by rcases hu with ⟨w, rfl⟩; omega
  have hterm : ∀ l ∈ Finset.Icc 1 j,
      (-1 : ℤ) ^ (l + 1) * t (2 ^ a * u) l =
        (if l ∣ u then (1 : ℤ) else 0) -
        (if ∃ d ∈ u.divisors, l = 2 ^ (a + 1) * d then (1 : ℤ) else 0) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    unfold t
    by_cases hodd : l % 2 = 1
    · have hl_odd : Odd l := Nat.odd_iff.mpr hodd
      have hsign : (-1 : ℤ) ^ (l + 1) = 1 := by
        rcases hl_odd with ⟨s, rfl⟩
        rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, pow_mul]; norm_num
      have hdvd : ((l : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ)) ↔ l ∣ u := by
        rw [Int.natCast_dvd_natCast]
        exact (hl_odd.coprime_two_right.pow_right a).dvd_mul_left
      have hno : ¬ ∃ d ∈ u.divisors, l = 2 ^ (a + 1) * d := by
        rintro ⟨d, _, rfl⟩
        rw [pow_succ', mul_assoc] at hodd
        omega
      rw [if_pos hodd, hsign, one_mul, if_neg hno, sub_zero, if_congr hdvd rfl rfl]
    · have hev : l % 2 = 0 := by omega
      obtain ⟨s, rfl⟩ : ∃ s, l = 2 * s := ⟨l / 2, by omega⟩
      have hs0 : 0 < s := by omega
      have hsign : (-1 : ℤ) ^ (2 * s + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hno_odd : ¬ (2 * s ∣ u) := by
        intro h
        have h2 : 2 ∣ u := (dvd_mul_right 2 s).trans h
        rcases hu with ⟨w, hw⟩; rcases h2 with ⟨v, hv⟩; omega
      have hev_iff : (((2 * s : ℕ) : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ) - ((2 * s / 2 : ℕ) : ℤ)) ↔
          ∃ d ∈ u.divisors, 2 * s = 2 ^ (a + 1) * d := by
        have hdiv2 : 2 * s / 2 = s := by omega
        rw [hdiv2]
        constructor
        · rintro ⟨z, hz⟩
          have hEq : ((2 ^ a * u : ℕ) : ℤ) = (s : ℤ) * (2 * z + 1) := by push_cast at hz ⊢; linarith
          have hz_nonneg : 0 ≤ z := by
            by_contra hneg
            have h1 : 2 * z + 1 ≤ -1 := by omega
            have h2 : (s : ℤ) * (2 * z + 1) ≤ -(s : ℤ) := by nlinarith
            have h3 : (0 : ℤ) < ((2 ^ a * u : ℕ) : ℤ) := by positivity
            omega
          let w : ℕ := (2 * z + 1).toNat
          have hw_odd : Odd w := ⟨z.toNat, by dsimp [w]; omega⟩
          have hnat : 2 ^ a * u = s * w := by
            have hcast : ((2 ^ a * u : ℕ) : ℤ) = ((s * w : ℕ) : ℤ) := by
              rw [hEq, Nat.cast_mul]; congr 1; dsimp [w]; omega
            exact_mod_cast hcast
          have h2a_dvd : 2 ^ a ∣ s := by
            have hcop : Nat.Coprime (2 ^ a) w := (hw_odd.coprime_two_right.pow_right a).symm
            exact hcop.dvd_of_dvd_mul_right ⟨u, hnat.symm⟩
          rcases h2a_dvd with ⟨d, rfl⟩
          have hdu : d ∣ u := by
            refine ⟨w, ?_⟩
            have h2a_pos : 0 < 2 ^ a := by positivity
            exact Nat.eq_of_mul_eq_mul_left h2a_pos (by linarith)
          refine ⟨d, Nat.mem_divisors.mpr ⟨hdu, hu0.ne'⟩, ?_⟩
          rw [pow_succ']; ring
        · rintro ⟨d, hd, hEq⟩
          rw [Nat.mem_divisors] at hd
          rcases hd.1 with ⟨w, hw⟩
          have hw_odd : Odd w := by
            rcases hu with ⟨t, ht⟩
            by_contra hnot
            rw [Nat.not_odd_iff_even] at hnot
            rcases hnot with ⟨v, hv⟩
            have : u = 2 * (d * v) := by rw [hw, hv]; ring
            omega
          rcases hw_odd with ⟨z, rfl⟩
          have hs_eq : s = 2 ^ a * d := by
            rw [pow_succ', mul_assoc] at hEq; omega
          refine ⟨(z : ℤ), ?_⟩
          push_cast
          have hnat : 2 ^ a * u = s * (2 * z + 1) := by rw [hw, hs_eq]; ring
          have hcast : ((2 ^ a * u : ℕ) : ℤ) = (s : ℤ) * (2 * (z : ℤ) + 1) := by exact_mod_cast hnat
          push_cast at hcast
          linarith
      rw [if_neg hodd, hsign, if_neg hno_odd, zero_sub, if_congr hev_iff rfl rfl]
      split_ifs <;> ring
  unfold width
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : ∑ l ∈ Finset.Icc 1 j, (if l ∣ u then (1 : ℤ) else 0) =
      ((u.divisors.filter (fun d => d ≤ j)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hlj⟩, hl⟩; exact ⟨⟨hl, hu0.ne'⟩, hlj⟩
    · rintro ⟨⟨hl, _⟩, hlj⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hl hu0, hlj⟩, hl⟩
  have h2 : ∑ l ∈ Finset.Icc 1 j, (if ∃ d ∈ u.divisors, l = 2 ^ (a + 1) * d then (1 : ℤ) else 0) =
      ((u.divisors.filter (fun d => 2 ^ (a + 1) * d ≤ j)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    symm
    refine Finset.card_bij (fun d _ => 2 ^ (a + 1) * d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd.1).1 hu0
      have h2pos : 0 < 2 ^ (a + 1) := by positivity
      exact ⟨⟨by nlinarith, hd.2⟩, ⟨d, hd.1, rfl⟩⟩
    · intro d₁ _ d₂ _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1)) hEq
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      rcases hl.2 with ⟨d, hd, rfl⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hl.1.2⟩, rfl⟩
  rw [h1, h2]
  have hpart : (u.divisors.filter (fun d => d ≤ j)).card =
      (u.divisors.filter (fun d => d ≤ j ∧ 2 ^ (a + 1) * d ≤ j)).card +
      (u.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (a + 1) * d)).card := by
    have hdisj : Disjoint
        (u.divisors.filter (fun d => d ≤ j ∧ 2 ^ (a + 1) * d ≤ j))
        (u.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (a + 1) * d)) := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hd, h1⟩
      by_cases h : 2 ^ (a + 1) * d ≤ j
      · exact Or.inl ⟨hd, h1, h⟩
      · exact Or.inr ⟨hd, h1, by omega⟩
    · rintro (⟨hd, h1, _⟩ | ⟨hd, h1, _⟩) <;> exact ⟨hd, h1⟩
  have hsub : u.divisors.filter (fun d => 2 ^ (a + 1) * d ≤ j) =
      u.divisors.filter (fun d => d ≤ j ∧ 2 ^ (a + 1) * d ≤ j) := by
    ext d; simp only [Finset.mem_filter]
    have h2ge : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by decide)
    constructor
    · rintro ⟨hd, hle⟩; exact ⟨hd, by nlinarith, hle⟩
    · rintro ⟨hd, _, hle⟩; exact ⟨hd, hle⟩
  rw [hsub, hpart]
  omega

private lemma divisors_prime_pow_mul_prime {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p ^ m * q).divisors =
      (Finset.range (m + 1)).image (fun i => p ^ i) ∪
      (Finset.range (m + 1)).image (fun i => p ^ i * q) := by
  have hne0 : p ^ m * q ≠ 0 := mul_ne_zero (pow_ne_zero m hp.ne_zero) hq.ne_zero
  have hcop : Nat.Coprime (p ^ m) q := (hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd hq.pos h
    have := hp.two_le
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h2 <;> omega)).pow_left m
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hd, _⟩
    have hmul := Nat.dvd_mul.mp hd
    rcases hmul with ⟨a, b, ha, hb, rfl⟩
    rw [Nat.dvd_prime_pow hp] at ha
    rcases ha with ⟨i, hi, rfl⟩
    rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
    · left; exact ⟨i, by omega, by ring⟩
    · right; exact ⟨i, by omega, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) q, hne0⟩
    · exact ⟨Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) q, hne0⟩

private lemma divisors_prime_pow_card {p r : ℕ} (hp : p.Prime) :
    (p ^ r).divisors.card = r + 1 := by
  have hset : (p ^ r).divisors = (Finset.range (r + 1)).image (fun i => p ^ i) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range, ne_eq, pow_eq_zero_iff',
      hp.ne_zero, false_and, not_false_eq_true, and_true, Nat.dvd_prime_pow hp]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le), Finset.card_range]

private lemma filter_pow_card_le {p m a j c : ℕ} :
    ((Finset.range (m + 1)).filter (fun i => p ^ i * c ≤ j ∧ j < 2 ^ (a + 1) * (p ^ i * c))).card ≤
      ((Finset.range (m + 1)).filter (fun t => p ^ t < 2 ^ (a + 1))).card := by
  set F := (Finset.range (m + 1)).filter (fun i => p ^ i * c ≤ j ∧ j < 2 ^ (a + 1) * (p ^ i * c))
  by_cases hne : F.Nonempty
  · let i₀ := F.min' hne
    have hi₀_mem : i₀ ∈ F := Finset.min'_mem F hne
    have hi₀_spec := (Finset.mem_filter.mp hi₀_mem).2
    refine Finset.card_le_card_of_injOn (fun i => i - i₀) ?_ ?_
    · intro i hi
      have hge : i₀ ≤ i := Finset.min'_le F i hi
      have hi_mem := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hi_mem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hpow : p ^ i = p ^ (i - i₀) * p ^ i₀ := by rw [← pow_add]; congr 1; omega
      have hlt : p ^ (i - i₀) * (p ^ i₀ * c) < 2 ^ (a + 1) * (p ^ i₀ * c) := by
        calc p ^ (i - i₀) * (p ^ i₀ * c) = p ^ i * c := by rw [hpow]; ring
          _ ≤ j := hi_mem.2.1
          _ < 2 ^ (a + 1) * (p ^ i₀ * c) := hi₀_spec.2
      exact Nat.lt_of_mul_lt_mul_right hlt
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : i₀ ≤ i₁ := Finset.min'_le F i₁ hi₁
      have h2 : i₀ ≤ i₂ := Finset.min'_le F i₂ hi₂
      dsimp at hEq
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem OMA.solution : OMA.R_oeis_a250070_R1_H1_R1.H1 := by
  intro n a m p q hn hm hp hq hpq hodd hbig ht
  set u := p ^ m * q
  set k := 2 ^ a * u
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra h
    have hp_eq2 : p = 2 := by omega
    subst hp_eq2
    have h2u : 2 ∣ u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q
    rcases hodd with ⟨t, ht'⟩; rcases h2u with ⟨v, hv⟩; omega
  have hq5 : 5 ≤ q := by
    have hq_odd : Odd q := by
      rcases hodd with ⟨t, ht'⟩
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      rcases hnot with ⟨v, hv⟩
      have : u = 2 * (p ^ m * v) := by dsimp [u]; rw [hv]; ring
      omega
    rcases hq_odd with ⟨t, ht'⟩; omega
  have hdiv_eq : u.divisors =
      (Finset.range (m + 1)).image (fun i => p ^ i) ∪
      (Finset.range (m + 1)).image (fun i => p ^ i * q) :=
    divisors_prime_pow_mul_prime hp hq hpq
  have hdisj_chains : Disjoint
      ((Finset.range (m + 1)).image (fun i => p ^ i))
      ((Finset.range (m + 1)).image (fun i => p ^ i * q)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨i₁, _, rfl⟩
    rcases h2 with ⟨i₂, _, hEq⟩
    have hqdvd : q ∣ p ^ i₁ := ⟨p ^ i₂, by linarith⟩
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hqdvd
    have := Nat.le_of_dvd hp.pos hqp
    omega
  have hwidth_split : ∀ j, width k j =
      (((Finset.range (m + 1)).filter (fun i => p ^ i ≤ j ∧ j < 2 ^ (a + 1) * p ^ i)).card : ℤ) +
      (((Finset.range (m + 1)).filter (fun i => p ^ i * q ≤ j ∧ j < 2 ^ (a + 1) * (p ^ i * q))).card : ℤ) := by
    intro j
    rw [width_eq_active_divisors hodd j, hdiv_eq, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj_chains.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.cast_add]
    congr 1
    · congr 1
      symm
      refine Finset.card_bij (fun i _ => p ^ i) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_image_of_mem _ hi.1, hi.2⟩
      · intro i₁ _ i₂ _ hEq; exact Nat.pow_right_injective hp.two_le hEq
      · intro d hd; rw [Finset.mem_filter, Finset.mem_image] at hd
        rcases hd.1 with ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hd.2⟩, rfl⟩
    · congr 1
      symm
      refine Finset.card_bij (fun i _ => p ^ i * q) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_image_of_mem _ hi.1, hi.2⟩
      · intro i₁ _ i₂ _ hEq
        exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right hq.pos hEq)
      · intro d hd; rw [Finset.mem_filter, Finset.mem_image] at hd
        rcases hd.1 with ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hd.2⟩, rfl⟩
  -- Helper: `2^(a+1) < p` leads to `n ≤ 2`, contradicting `small_shape` + `unimodal_iff`
  have hcontra_large_p : 2 ^ (a + 1) < p → False := by
    intro hlt_p
    have hW1 : ((Finset.range (m + 1)).filter (fun t => p ^ t < 2 ^ (a + 1))).card ≤ 1 := by
      have hsub : (Finset.range (m + 1)).filter (fun t => p ^ t < 2 ^ (a + 1)) ⊆ {0} := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_singleton]
        by_contra ht0
        have : p ≤ p ^ t := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle2 : ∀ j, width k j ≤ 2 := by
      intro j
      rw [hwidth_split j]
      have hc1 : ((Finset.range (m + 1)).filter (fun i => p ^ i ≤ j ∧ j < 2 ^ (a + 1) * p ^ i)).card ≤ 1 := by
        have := filter_pow_card_le (p := p) (m := m) (a := a) (j := j) (c := 1)
        simpa using this.trans hW1
      have hc2 : ((Finset.range (m + 1)).filter (fun i => p ^ i * q ≤ j ∧ j < 2 ^ (a + 1) * (p ^ i * q))).card ≤ 1 :=
        (filter_pow_card_le (p := p) (m := m) (a := a) (j := j) (c := q)).trans hW1
      omega
    rcases ht.1.2.1 with ⟨jmax, _, hjmax⟩
    have hn_le2 : n ≤ 2 := by
      have := hle2 jmax; omega
    have hunim : Unimodal k := small_shape ht (by omega)
    have hle_u : u ≤ 2 ^ (a + 1) := (unimodal_iff hodd).mp hunim
    omega
  -- Suppose `¬ SinglePart k`; get `1 ≤ j₀ ≤ rowLen k` with `width k j₀ = 0`
  by_contra hnot
  unfold SinglePart at hnot
  push Not at hnot
  rcases hnot with ⟨idx, hidx, hzero⟩
  rw [Finset.mem_Icc] at hidx
  set j₀ := min idx (2 * rowLen k - idx)
  have hj₀_pos : 1 ≤ j₀ := by dsimp [j₀]; omega
  have hj₀_le : j₀ ≤ rowLen k := by dsimp [j₀]; omega
  have hj₀_zero : width k j₀ = 0 := hzero
  have hj₀_lt_u : j₀ < u := by
    have hrow := (row_iff k j₀).mp hj₀_le
    have h2k : 2 * k = 2 ^ (a + 1) * u := by dsimp [k]; rw [pow_succ']; ring
    rw [h2k] at hrow
    by_contra hge
    have h1 : u * (u + 1) ≤ j₀ * (j₀ + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 ^ (a + 1) * u < u * u := Nat.mul_lt_mul_of_pos_right hbig (by positivity)
    nlinarith
  have hall_closed : ∀ d ∈ u.divisors, d ≤ j₀ → 2 ^ (a + 1) * d ≤ j₀ := by
    intro d hd hdj
    rw [width_eq_active_divisors hodd j₀] at hj₀_zero
    have hcard0 : (u.divisors.filter (fun d => d ≤ j₀ ∧ j₀ < 2 ^ (a + 1) * d)).card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0
    by_contra hlt
    have hmem : d ∈ u.divisors.filter (fun d => d ≤ j₀ ∧ j₀ < 2 ^ (a + 1) * d) :=
      Finset.mem_filter.mpr ⟨hd, hdj, by omega⟩
    rw [hcard0] at hmem
    exact Finset.notMem_empty d hmem
  -- Analyze `S₁ = {i ≤ m | p^i ≤ j₀}`
  set S₁ := (Finset.range (m + 1)).filter (fun i => p ^ i ≤ j₀)
  have hS₁_ne : S₁.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hj₀_pos⟩⟩
  let r₁ := S₁.max' hS₁_ne
  have hr₁_mem : r₁ ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
  have hr₁_bd := Finset.mem_filter.mp hr₁_mem
  have hr₁_le : r₁ ≤ m := by rw [Finset.mem_range] at hr₁_bd; omega
  have hr₁_closed : 2 ^ (a + 1) * p ^ r₁ ≤ j₀ :=
    hall_closed (p ^ r₁) (by rw [hdiv_eq]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr₁_bd.1)) hr₁_bd.2
  by_cases hr₁_lt : r₁ < m
  · have hnot_mem : r₁ + 1 ∉ S₁ := fun h => by have := Finset.le_max' S₁ (r₁ + 1) h; omega
    have hj₀_lt_next : j₀ < p ^ (r₁ + 1) := by
      by_contra hle
      exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
    rw [pow_succ'] at hj₀_lt_next
    have hlt_p : 2 ^ (a + 1) < p := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hr₁_closed hj₀_lt_next)
    exact hcontra_large_p hlt_p
  · have hr₁_eq : r₁ = m := by omega
    rw [hr₁_eq] at hr₁_closed
    by_cases hq_le : q ≤ j₀
    · set S₂ := (Finset.range (m + 1)).filter (fun i => p ^ i * q ≤ j₀)
      have hS₂_ne : S₂.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hq_le⟩⟩
      let r₂ := S₂.max' hS₂_ne
      have hr₂_mem : r₂ ∈ S₂ := Finset.max'_mem S₂ hS₂_ne
      have hr₂_bd := Finset.mem_filter.mp hr₂_mem
      have hr₂_le : r₂ ≤ m := by rw [Finset.mem_range] at hr₂_bd; omega
      have hr₂_closed : 2 ^ (a + 1) * (p ^ r₂ * q) ≤ j₀ :=
        hall_closed (p ^ r₂ * q) (by rw [hdiv_eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr₂_bd.1)) hr₂_bd.2
      by_cases hr₂_lt : r₂ < m
      · have hnot_mem : r₂ + 1 ∉ S₂ := fun h => by have := Finset.le_max' S₂ (r₂ + 1) h; omega
        have hj₀_lt_next : j₀ < p ^ (r₂ + 1) * q := by
          by_contra hle
          exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
        have hmul : p ^ (r₂ + 1) * q = p * (p ^ r₂ * q) := by rw [pow_succ']; ring
        rw [hmul] at hj₀_lt_next
        have hlt_p : 2 ^ (a + 1) < p := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hr₂_closed hj₀_lt_next)
        exact hcontra_large_p hlt_p
      · have hr₂_eq : r₂ = m := by omega
        have hu_le : u ≤ j₀ := by dsimp [u]; rw [← hr₂_eq]; exact hr₂_bd.2
        omega
    · -- Main case: `2^(a+1) * p^m ≤ j₀ < q`!
      have hgap : 2 ^ (a + 1) * p ^ m < q := by omega
      set W := ((Finset.range (m + 1)).filter (fun t => p ^ t < 2 ^ (a + 1))).card
      have hle_W : ∀ j, width k j ≤ (W : ℤ) := by
        intro j
        rw [hwidth_split j]
        by_cases hjq : j < q
        · have hF2_empty : (Finset.range (m + 1)).filter (fun i => p ^ i * q ≤ j ∧ j < 2 ^ (a + 1) * (p ^ i * q)) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, hle, _⟩
            have : q ≤ p ^ i * q := Nat.le_mul_of_pos_left q (by positivity)
            omega
          rw [hF2_empty, Finset.card_empty, Nat.cast_zero, add_zero]
          have h1 := filter_pow_card_le (p := p) (m := m) (a := a) (j := j) (c := 1)
          simpa [W] using h1
        · have hF1_empty : (Finset.range (m + 1)).filter (fun i => p ^ i ≤ j ∧ j < 2 ^ (a + 1) * p ^ i) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hi, _, hlt⟩
            have h1 : p ^ i ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
            have h2 : 2 ^ (a + 1) * p ^ i ≤ 2 ^ (a + 1) * p ^ m := Nat.mul_le_mul_left _ h1
            omega
          rw [hF1_empty, Finset.card_empty, Nat.cast_zero, zero_add]
          have h2 := filter_pow_card_le (p := p) (m := m) (a := a) (j := j) (c := q)
          exact_mod_cast h2
      rcases ht.1.2.1 with ⟨jmax, _, hjmax⟩
      have hn_le_W : n ≤ W := by
        have := hle_W jmax; omega
      have hW_le_m : W ≤ m + 1 :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      have hn1_le_m : n - 1 ≤ m := by omega
      have hpn1_lt : p ^ (n - 1) < 2 ^ (a + 1) := by
        by_contra hge
        have hsub : (Finset.range (m + 1)).filter (fun t => p ^ t < 2 ^ (a + 1)) ⊆ Finset.range (n - 1) := by
          intro t ht'
          rw [Finset.mem_filter] at ht'
          rw [Finset.mem_range]
          by_contra htle
          have : p ^ (n - 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
          omega
        have hWle : W ≤ n - 1 := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
        omega
      have h3_le_p : 3 ^ (n - 1) ≤ p ^ (n - 1) := Nat.pow_le_pow_left hp3 (n - 1)
      have h3_lt : 3 ^ (n - 1) < 2 ^ (a + 1) := lt_of_le_of_lt h3_le_p hpn1_lt
      let b := Nat.log 2 (3 ^ (n - 1))
      have h2b_le : 2 ^ b ≤ 3 ^ (n - 1) := Nat.pow_log_le_self 2 (by positivity)
      have h3_lt_2b1 : 3 ^ (n - 1) < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) (3 ^ (n - 1))
      have hb_le_a : b ≤ a := by
        have hlt : 2 ^ b < 2 ^ (a + 1) := lt_of_le_of_lt h2b_le h3_lt
        have : b < a + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      let K := 2 ^ b * 3 ^ (n - 1)
      have hK_pos : 1 ≤ K := Nat.mul_pos (by positivity) (by positivity)
      have hK_odd : Odd (3 ^ (n - 1)) := Odd.pow (by decide)
      have hK_max : HasMaxWidth K n := by
        have hm' := unimodal_max hK_odd (le_of_lt h3_lt_2b1)
        have hcard : (3 ^ (n - 1)).divisors.card = n := by
          rw [divisors_prime_pow_card (by decide : Nat.Prime 3)]
          omega
        rwa [hcard] at hm'
      have hK_lt : K < k := by
        have h1 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hb_le_a
        have h2 : 3 ^ (n - 1) ≤ p ^ m := h3_le_p.trans (Nat.pow_le_pow_right hp.pos hn1_le_m)
        have h3 : p ^ m < u := lt_mul_of_one_lt_right (by positivity) (by omega : 1 < q)
        exact Nat.mul_lt_mul_of_le_of_lt h1 (lt_of_le_of_lt h2 h3) (by positivity)
      have hk_le_K : k ≤ K := ht.2 ⟨hK_pos, hK_max⟩
      omega
