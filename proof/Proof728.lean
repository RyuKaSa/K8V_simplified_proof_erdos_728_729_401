/-
A short proof of Erdős problem 728.
Written by Claude Opus 5.6 (Anthropic), directed by RyuKaSa. CC0 1.0.
The statement `erdos_728` is the one of google-deepmind/formal-conjectures (Apache-2.0).
The mathematics is not new: see solution.md and novelty.md for the credits.
-/
import Mathlib

open Finset Filter Real
open scoped Nat Topology

namespace Erdos728

/-- Summing over `m < N * p` is summing over `m / p < N` and `m % p < p`. -/
lemma sum_split (p N : ℕ) (F G : ℕ → ℕ) :
    ∑ m ∈ range (N * p), F (m / p) * G (m % p) = (∑ m ∈ range N, F m) * ∑ r ∈ range p, G r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ, add_mul, mul_sum _ _ (F N)]
    refine congrArg _ (sum_congr rfl fun r hr => ?_)
    have h := mem_range.1 hr
    simp [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.add_div_of_dvd_right, Nat.zero_lt_of_lt h]

/-- Give a base-`p` digit `d < p / 2` weight `2` and a larger one weight `1`. The product of the
weights of the last `D` digits of `m` is at most `(5 / 3) ^ D` on average. -/
lemma sum_weights {p : ℕ} (hp : 2 ≤ p) (D N : ℕ) : 3 ^ D * ∑ m ∈ range (N * p ^ D),
    ∏ i ∈ range D, (if 2 * (m / p ^ i % p) < p then 2 else 1) ≤ N * (5 * p) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h1 := sum_split p (N * p ^ D) (fun m => ∏ i ∈ range D,
      if 2 * (m / p ^ i % p) < p then 2 else 1) (fun d => if 2 * d < p then 2 else 1)
    have h2 : 3 * ∑ d ∈ range p, (if 2 * d < p then 2 else 1) ≤ 5 * p := by
      have h3 : {d ∈ range p | 2 * d < p} = range ((p + 1) / 2) := by ext; simp; omega
      have h4 : {d ∈ range p | ¬ 2 * d < p} = Ico ((p + 1) / 2) p := by ext; simp; omega
      rw [sum_ite, h3, h4]
      simp; omega
    simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
    simp only [prod_range_succ', pow_zero, Nat.div_one]
    rw [pow_succ p, ← mul_assoc, h1, pow_succ, mul_mul_mul_comm, pow_succ, ← mul_assoc N]
    exact Nat.mul_le_mul ih h2

/-- Few `m < 2 * M` have a multiple of `p ^ T` in `(m, m + k]`, or fewer than `T` large digits
(`≥ p / 2`) among the last `8 * T`. -/
lemma card_bad {k T p M : ℕ} (hp : 2 ≤ p) (hM : p ^ (8 * T) ≤ 2 * M) :
    2 ^ T * #{m ∈ range (2 * M) | ¬ m % p ^ T + k < p ^ T ∨
      ¬ T ≤ #{i ∈ range (8 * T) | p ≤ 2 * (m / p ^ i % p)}} ≤ 4 * M * (k + 1) := by
  obtain ⟨N, h1, h2⟩ : ∃ N, 2 * M ≤ N * p ^ (8 * T) ∧ N * p ^ (8 * T) ≤ 4 * M := by
    have h1 := Nat.div_mul_le_self (2 * M) (p ^ (8 * T))
    have h2 := Nat.lt_div_mul_add (a := 2 * M) (by positivity : 0 < p ^ (8 * T))
    exact ⟨2 * M / p ^ (8 * T) + 1, by rw [add_one_mul]; omega, by rw [add_one_mul]; omega⟩
  have hA : 2 ^ T * #{m ∈ range (N * p ^ (8 * T)) | ¬ m % p ^ T + k < p ^ T} ≤ 4 * M * k := by
    have h3 : N * p ^ (8 * T) = N * p ^ (7 * T) * p ^ T := by ring
    have h4 := sum_split (p ^ T) (N * p ^ (7 * T)) 1 (if ¬ · + k < p ^ T then 1 else 0)
    have h5 : #{r ∈ range (p ^ T) | ¬ r + k < p ^ T} ≤ k := by
      have : {r ∈ range (p ^ T) | ¬ r + k < p ^ T} = Ico (p ^ T - k) (p ^ T) := by grind
      rw [this, Nat.card_Ico]; omega
    simp only [Pi.one_apply, one_mul, ← card_filter, sum_const, card_range, smul_eq_mul,
      mul_one] at h4
    rw [h3] at h2 ⊢
    grw [h4, h5, hp, ← h2]
    exact le_of_eq (by ring)
  have hB : 2 ^ T * #{m ∈ range (N * p ^ (8 * T)) |
      ¬ T ≤ #{i ∈ range (8 * T) | p ≤ 2 * (m / p ^ i % p)}} ≤ 4 * M := by
    set B := {m ∈ range (N * p ^ (8 * T)) |
      ¬ T ≤ #{i ∈ range (8 * T) | p ≤ 2 * (m / p ^ i % p)}} with hB
    have h3 : #B * 2 ^ (7 * T) ≤ ∑ m ∈ B, ∏ i ∈ range (8 * T),
        if 2 * (m / p ^ i % p) < p then 2 else 1 := card_nsmul_le_sum _ _ _ fun m hm => by
      have h4 := card_filter_add_card_filter_not (s := range (8 * T))
        (fun i => p ≤ 2 * (m / p ^ i % p))
      have h5 := (mem_filter.1 hm).2
      simp only [not_le, card_range] at h4 h5
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 5 ^ (8 * T) ≤ 3 ^ (8 * T) * 2 ^ (6 * T) := by
      simp only [pow_mul, ← mul_pow]; gcongr; norm_num
    refine le_of_mul_le_mul_left (a := 3 ^ (8 * T) * 2 ^ (6 * T)) ?_ (by positivity)
    calc _ = 3 ^ (8 * T) * (#B * 2 ^ (7 * T)) := by ring
      _ ≤ N * (5 * p) ^ (8 * T) := by grw [h3, hB, filter_subset, sum_weights hp]
      _ = N * p ^ (8 * T) * 5 ^ (8 * T) := by rw [mul_pow]; ring
      _ ≤ _ := by grw [h2, h4, mul_comm]
  rw [filter_or]
  grw [card_union_le, range_mono h1, mul_add, hA, hB, mul_add, mul_one]

/-- Kummer's theorem: if `m` is not bad at any prime `p ≤ 2 * k`, then `m + m` has at least as many
carries as `m + k`. For `p > 2 * k` every carry of `m + k` is one of `m + m`. -/
lemma choose_dvd {m k T : ℕ} (h : ∀ p, p.Prime → p ≤ 2 * k → m % p ^ T + k < p ^ T ∧
    T ≤ #{i ∈ range (8 * T) | p ≤ 2 * (m / p ^ i % p)}) : (m + k).choose k ∣ (m + m).choose m := by
  refine (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos (by omega)).ne'
    (Nat.choose_pos (by omega)).ne').1 fun p hp => ?_
  let b := Nat.log p (m + k) + Nat.log p (m + m) + 8 * T + 1
  rw [Nat.factorization_choose' hp (by omega : _ < b),
    Nat.factorization_choose' hp (by omega : _ < b)]
  rcases le_or_gt p (2 * k) with hpk | hpk
  · obtain ⟨h1, h2⟩ := h p hp hpk
    refine ((card_le_card (t := Ico 1 (T + 1)) fun i hi => ?_).trans (by simpa)).trans
      (card_le_card_of_injOn (· + 1) (fun i hi => ?_) (by simp))
    · simp only [mem_filter, mem_Ico] at hi ⊢
      refine ⟨hi.1.1, by_contra fun hiT => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : T ≤ i)
      grind [Nat.mod_mul (x := m) (a := p ^ T) (b := p ^ j), Nat.mod_le k (p ^ (T + j)),
        Nat.mul_le_mul_left (p ^ T) (Nat.mod_lt (m / p ^ T) (pow_pos hp.pos j))]
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_Ico] at hi ⊢
      grind [Nat.mod_pow_succ, Nat.mul_le_mul_left (p ^ i) hi.2]
  · refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_Ico] at hi ⊢
    grind [Nat.le_self_pow (by omega : i ≠ 0) p, Nat.mod_le k (p ^ i)]

/-- The union bound over `p ≤ 2 * k`: some `m` in `[M, 2 * M)` is not bad at any of them. -/
lemma exists_choose_dvd {k T M : ℕ} (hT : 8 * k * (k + 1) < 2 ^ T) (hM0 : 0 < M)
    (hM : (2 * k) ^ (8 * T) ≤ 2 * M) :
    ∃ m, M ≤ m ∧ m < 2 * M ∧ (m + k).choose k ∣ (m + m).choose m := by
  by_contra! h
  have h1 : Ico M (2 * M) ⊆ (Icc 2 (2 * k)).biUnion fun p => {m ∈ range (2 * M) |
      ¬ m % p ^ T + k < p ^ T ∨ ¬ T ≤ #{i ∈ range (8 * T) | p ≤ 2 * (m / p ^ i % p)}} := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Ico.1 hm
    by_contra h1
    refine h m hm1 hm2 (choose_dvd (T := T) fun p hp hpk => ?_)
    simp only [mem_biUnion, mem_filter, mem_Icc, mem_range, not_exists, not_and, not_or,
      not_not] at h1
    exact h1 p ⟨hp.two_le, hpk⟩ hm2
  have h2 := Nat.mul_le_mul_left (2 ^ T) ((card_le_card h1).trans card_biUnion_le)
  rw [mul_sum] at h2
  have h3 := h2.trans (sum_le_card_nsmul _ _ (4 * M * (k + 1)) fun p hp =>
    card_bad (mem_Icc.1 hp).1 ((Nat.pow_le_pow_left (mem_Icc.1 hp).2 _).trans hM))
  grw [Nat.card_Ico, Nat.card_Icc, smul_eq_mul, show 2 * k + 1 - 2 ≤ 2 * k by omega] at h3
  rw [show 2 * M - M = M by omega] at h3
  nlinarith [Nat.mul_lt_mul_of_pos_right hT hM0]

/-- **Erdős problem 728** -/
theorem erdos_728 :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ C > (0 : ℝ), ∀ C' > C,
      ∃ a b n : ℕ,
        0 < n ∧
        ε * n < a ∧
        ε * n < b ∧
        a ! * b ! ∣ n ! * (a + b - n)! ∧
        a + b > n + C * log n ∧
        a + b < n + C' * log n := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε C hC C' hC'
  obtain ⟨c, hc1, hc2⟩ := exists_between hC'
  have hc := hC.trans hc1
  -- Take `k = 2 ^ s` with `s` large, and `m` of size `exp (k / c)`.
  obtain ⟨s, h1, hs, h2⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
    |>.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (112 * c))).and <|
    (eventually_ge_atTop 1).and <| (tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    |>.eventually_gt_atTop (C * (c * log 8) / (c - C)))).exists
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ s := ⟨_, rfl⟩
  have hk' : (2 : ℝ) ^ s = k := by exact_mod_cast hk.symm
  have hk0 : (0 : ℝ) < k := hk' ▸ by positivity
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  rw [hk', div_lt_div_iff₀ hk0 (by positivity)] at h1
  rw [hk', div_lt_iff₀ (sub_pos.2 hc1)] at h2
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈exp (k / c)⌉₊ := ⟨_, rfl⟩
  have hM1 : exp (k / c) ≤ M := hM ▸ Nat.le_ceil _
  have hM2 : (M : ℝ) < exp (k / c) + 1 := hM ▸ Nat.ceil_lt_add_one (exp_pos _).le
  have hM3 : (2 * k) ^ (8 * (2 * s + 5)) ≤ M := by
    refine Nat.cast_le.1 (le_trans ?_ hM1)
    rw [hk, ← pow_succ', Nat.cast_pow, pow_le_iff_le_log (by positivity) (exp_pos _), log_exp,
      Nat.cast_pow, log_pow, le_div_iff₀ hc]
    have h3 : (2 * s + 5) * ((s + 1) * log 2) ≤ 14 * s ^ 2 := by
      nlinarith [log_two_lt_d9, log_two_gt_d9]
    push_cast; nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
  have hM0 : 0 < M := Nat.cast_pos.1 ((exp_pos _).trans_le hM1)
  obtain ⟨m, hm1, hm2, h3⟩ := exists_choose_dvd (k := k) (T := 2 * s + 5)
    (by rw [pow_add, pow_mul', ← hk]; nlinarith [Nat.cast_pos.1 hk0]) hM0 (hM3.trans (by omega))
  have h4 : k / c ≤ log (m + m : ℕ) := (le_log_iff_exp_le (by norm_cast; omega)).2
    (hM1.trans (Nat.cast_le.2 (by omega)))
  have h5 : log (m + m : ℕ) ≤ k / c + log 8 := by
    have h6 : ((m + m : ℕ) : ℝ) ≤ 4 * M := by exact_mod_cast (by omega : m + m ≤ 4 * M)
    rw [log_le_iff_le_exp (by norm_cast; omega), exp_add, exp_log (by norm_num)]
    linarith [one_le_exp (by positivity : 0 ≤ k / c)]
  have hL := (by positivity : 0 < k / c).trans_le h4
  rw [div_le_iff₀ hc] at h4
  rw [← sub_le_iff_le_add, le_div_iff₀ hc] at h5
  have h6 : C * log (m + m : ℕ) < k := lt_of_mul_lt_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left h5 hC.le]) hc.le
  have h7 := h4.trans_lt (mul_lt_mul_of_pos_left hc2 hL)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  refine ⟨m + k, m, m + m, by omega, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 3 =>
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, by rw [show m + k + m - (m + m) = k by omega, mul_right_comm,
      ← Nat.add_choose_mul_factorial_mul_factorial m k,
      ← Nat.add_choose_mul_factorial_mul_factorial m m, hq]; ring⟩
  all_goals push_cast at *; nlinarith [hε.1, hε.2]

end Erdos728

#print axioms Erdos728.erdos_728
