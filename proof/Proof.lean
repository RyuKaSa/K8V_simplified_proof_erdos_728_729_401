/-
Short proofs of Erdős problems 728, 729 and 401 from one theorem, `ErdosFactorial.main`.
Written by Claude Opus 5.6 (Anthropic), directed by RyuKaSa. CC0 1.0.
The statements `erdos_728`, `erdos_729` and `erdos_401` are those of
google-deepmind/formal-conjectures (Apache-2.0).
The mathematics is not new: see solution.md and novelty.md for the credits.
-/
import Mathlib

open Finset Filter Real
open scoped Nat Topology

namespace ErdosFactorial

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

/-- No multiple of `p ^ T` lies in `(m, m + k]`, and at least `t` of the last `8 * t` digits of `m`
in base `p` are at least `p / 2`. -/
def Good (k T t p m : ℕ) : Prop :=
  m % p ^ T + k < p ^ T ∧ t ≤ #{i ∈ range (8 * t) | p ≤ 2 * (m / p ^ i % p)}

open Classical in
/-- Few `m < 2 * M` are not good. -/
lemma card_bad {k T t p M : ℕ} (hp : 2 ≤ p) (hT : T ≤ t) (hM : p ^ (8 * t) ≤ 2 * M) :
    2 ^ T * #{m ∈ range (2 * M) | ¬ Good k T t p m} ≤ 4 * M * (k + 1) := by
  obtain ⟨N, h1, h2⟩ : ∃ N, 2 * M ≤ N * p ^ (8 * t) ∧ N * p ^ (8 * t) ≤ 4 * M := by
    have h1 := Nat.div_mul_le_self (2 * M) (p ^ (8 * t))
    have h2 := Nat.lt_div_mul_add (a := 2 * M) (by positivity : 0 < p ^ (8 * t))
    exact ⟨2 * M / p ^ (8 * t) + 1, by rw [add_one_mul]; omega, by rw [add_one_mul]; omega⟩
  have hA : 2 ^ T * #{m ∈ range (N * p ^ (8 * t)) | ¬ m % p ^ T + k < p ^ T} ≤ 4 * M * k := by
    have h3 : N * p ^ (8 * t) = N * p ^ (8 * t - T) * p ^ T := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    have h4 := sum_split (p ^ T) (N * p ^ (8 * t - T)) 1 (if ¬ · + k < p ^ T then 1 else 0)
    have h5 : #{r ∈ range (p ^ T) | ¬ r + k < p ^ T} ≤ k := by
      have : {r ∈ range (p ^ T) | ¬ r + k < p ^ T} = Ico (p ^ T - k) (p ^ T) := by grind
      rw [this, Nat.card_Ico]; omega
    simp only [Pi.one_apply, one_mul, ← card_filter, sum_const, card_range, smul_eq_mul,
      mul_one] at h4
    rw [h3] at h2 ⊢
    grw [h4, h5, hp, ← h2]
    exact le_of_eq (by ring)
  have hB : 2 ^ T * #{m ∈ range (N * p ^ (8 * t)) |
      ¬ t ≤ #{i ∈ range (8 * t) | p ≤ 2 * (m / p ^ i % p)}} ≤ 4 * M := by
    set B := {m ∈ range (N * p ^ (8 * t)) |
      ¬ t ≤ #{i ∈ range (8 * t) | p ≤ 2 * (m / p ^ i % p)}} with hB
    have h3 : #B * 2 ^ (7 * t) ≤ ∑ m ∈ B, ∏ i ∈ range (8 * t),
        if 2 * (m / p ^ i % p) < p then 2 else 1 := card_nsmul_le_sum _ _ _ fun m hm => by
      have h4 := card_filter_add_card_filter_not (s := range (8 * t))
        (fun i => p ≤ 2 * (m / p ^ i % p))
      have h5 := (mem_filter.1 hm).2
      simp only [not_le, card_range] at h4 h5
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 5 ^ (8 * t) ≤ 3 ^ (8 * t) * 2 ^ (6 * t) := by
      simp only [pow_mul, ← mul_pow]; gcongr; norm_num
    grw [← h2, pow_le_pow_right₀ one_le_two hT]
    refine le_of_mul_le_mul_left (a := 3 ^ (8 * t) * 2 ^ (6 * t)) ?_ (by positivity)
    calc _ = 3 ^ (8 * t) * (#B * 2 ^ (7 * t)) := by ring
      _ ≤ N * (5 * p) ^ (8 * t) := by grw [h3, hB, filter_subset, sum_weights hp]
      _ ≤ _ := by rw [mul_pow]; grw [h4]; exact le_of_eq (by ring)
  simp only [Good, not_and_or, filter_or]
  grw [card_union_le, range_mono h1, mul_add, hA, hB, mul_add, mul_one]

/-- Some `m` in `[M, 2 * M)` is good at all primes `p ≤ 2 * k`. -/
lemma exists_good {k T M : ℕ} (u : ℕ → ℕ) (hT : 8 * k * (k + 1) < 2 ^ T) (hM0 : 0 < M)
    (hM : ∀ p, p.Prime → p ≤ 2 * k → p ^ (8 * (T + u p)) ≤ 2 * M) :
    ∃ m, M ≤ m ∧ m < 2 * M ∧ ∀ p, p.Prime → p ≤ 2 * k → Good k T (T + u p) p m := by
  classical
  by_contra! h
  have h1 : Ico M (2 * M) ⊆ {p ∈ Ioc 0 (2 * k) | p.Prime}.biUnion
      fun p => {m ∈ range (2 * M) | ¬ Good k T (T + u p) p m} := fun m hm => by
    obtain ⟨hm1, hm2⟩ := mem_Ico.1 hm
    obtain ⟨p, hp, hpk, h2⟩ := h m hm1 hm2
    exact mem_biUnion.2 ⟨p, by simp [hp, hpk, hp.pos], by simp [hm2, h2]⟩
  have h2 := Nat.mul_le_mul_left (2 ^ T) ((card_le_card h1).trans card_biUnion_le)
  rw [mul_sum] at h2
  have h3 := h2.trans (sum_le_card_nsmul _ _ (4 * M * (k + 1)) fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    exact card_bad hp2.two_le (Nat.le_add_right _ _) (hM p hp2 (mem_Ioc.1 hp1).2))
  grw [Nat.card_Ico, smul_eq_mul, card_filter_le, Nat.card_Ioc, Nat.sub_zero] at h3
  rw [show 2 * M - M = M by omega] at h3
  nlinarith [Nat.mul_lt_mul_of_pos_right hT hM0]

/-- Kummer's theorem: if `m` is good at `p`, then `m + m` has at least `u` more carries than
`m + k`. For `p > 2 * k`, every carry of `m + k` is one of `m + m`. -/
lemma carries {p m k T u : ℕ} (hp : p.Prime) (h : p ≤ 2 * k → Good k T (T + u) p m)
    (hu : 2 * k < p → u = 0) :
    ((m + k).choose k).factorization p + u ≤ ((m + m).choose m).factorization p := by
  let b := Nat.log p (m + k) + Nat.log p (m + m) + 8 * (T + u) + 1
  rw [Nat.factorization_choose' hp (by omega : _ < b),
    Nat.factorization_choose' hp (by omega : _ < b)]
  rcases le_or_gt p (2 * k) with hpk | hpk
  · have h1 : {i ∈ Ico 1 b | p ^ i ≤ k % p ^ i + m % p ^ i} ⊆ Ico 1 (T + 1) := fun i hi => by
      simp only [mem_filter, mem_Ico] at hi ⊢
      refine ⟨hi.1.1, by_contra fun hiT => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : T ≤ i)
      grind [(h hpk).1, Nat.mod_mul (x := m) (a := p ^ T) (b := p ^ j), Nat.mod_le k (p ^ (T + j)),
        Nat.mul_le_mul_left (p ^ T) (Nat.mod_lt (m / p ^ T) (pow_pos hp.pos j))]
    have h2 := (h hpk).2.trans (card_le_card_of_injOn (· + 1) (fun i hi => ?_) (by simp)
      (t := {i ∈ Ico 1 b | p ^ i ≤ m % p ^ i + m % p ^ i}))
    · grw [h1, Nat.card_Ico, ← h2]; omega
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_Ico] at hi ⊢
      grind [Nat.mod_pow_succ, Nat.mul_le_mul_left (p ^ i) hi.2]
  · rw [hu hpk, add_zero]
    refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_Ico] at hi ⊢
    grind [Nat.le_self_pow (by omega : i ≠ 0) p, Nat.mod_le k (p ^ i)]

/-- **Main theorem.** There are infinitely many `m`, `k` with `C log (2 m) < k < C' log (2 m)` and
`(m + k)! m! ∣ (2 m)! k!`, and the primes above a constant do not need the factor `k!`. -/
theorem main {C C' : ℝ} (hC : 0 < C) (hC' : C < C') : ∃ K ≥ 3, ∀ N : ℕ, ∃ m k : ℕ,
    N < m ∧ 0 < k ∧ k ≤ m ∧ C * log (m + m : ℕ) < k ∧ k < C' * log (m + m : ℕ) ∧
    (m + k)! * m ! ∣ (m + m)! * k ! ∧
    ∀ p, p.Prime → K < p → ((m + k)! * m !).factorization p ≤ ((m + m)!).factorization p := by
  obtain ⟨c, hc1, hc2⟩ := exists_between hC'
  have hc := hC.trans hc1
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / (32 * c)))).and (eventually_ge_atTop 3))
  refine ⟨K, (hK K le_rfl).2, fun N => ?_⟩
  -- Take `k = 2 ^ s` with `s` large.
  obtain ⟨s, h1, hs, h2⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
    |>.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (224 * c))).and <|
    (eventually_ge_atTop 1).and <| (tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    |>.eventually_gt_atTop (max (N : ℝ) (C * (c * log 8) / (c - C))))).exists
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ s := ⟨_, rfl⟩
  have hk' : (2 : ℝ) ^ s = k := by exact_mod_cast hk.symm
  rw [hk', div_lt_div_iff₀ (hk' ▸ by positivity) (by positivity)] at h1
  rw [hk', max_lt_iff, div_lt_iff₀ (sub_pos.2 hc1)] at h2
  have hk0 : 0 < k := hk ▸ Nat.two_pow_pos s
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  -- The surplus needed at `p`, and a bound for it.
  let u p := if K < p then (k !).factorization p else 0
  have hu {p : ℕ} (hp : p.Prime) : 16 * c * (u p * log p) ≤ k := by
    by_cases hpK : K < p
    · have h3 := (hK p hpK.le).1
      have h4 := (Nat.sub_one_mul_factorization_factorial (n := k) hp).trans_le (Nat.sub_le _ _)
      have h5 : (p : ℝ) * (k !).factorization p ≤ 2 * k := by
        have := hp.two_le
        exact_mod_cast (Nat.mul_le_mul_right _ (by omega : p ≤ 2 * (p - 1))).trans (by linarith)
      rw [norm_of_nonneg (log_natCast_nonneg p), id, norm_of_nonneg p.cast_nonneg,
        one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h3
      simp only [u, hpK, ite_true]
      nlinarith [mul_le_mul_of_nonneg_left h3 ((k !).factorization p).cast_nonneg]
    · simp [u, hpK]
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈exp (k / c)⌉₊ := ⟨_, rfl⟩
  have hM1 : exp (k / c) ≤ M := hM ▸ Nat.le_ceil _
  have hM2 : (M : ℝ) < exp (k / c) + 1 := hM ▸ Nat.ceil_lt_add_one (exp_pos _).le
  have hM3 {p : ℕ} (hp : p.Prime) (hpk : p ≤ 2 * k) : p ^ (8 * (2 * s + 5 + u p)) ≤ M := by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
    have h3 : log p ≤ s + 1 := by
      have h := log_le_log hp0 (Nat.cast_le.2 (hpk.trans_eq (hk ▸ pow_succ' 2 s).symm))
      push_cast [log_pow] at h; nlinarith [log_two_lt_d9]
    refine Nat.cast_le.1 (le_trans ?_ hM1)
    rw [Nat.cast_pow, pow_le_iff_le_log hp0 (exp_pos _), log_exp, le_div_iff₀ hc]
    have h4 : (2 * s + 5) * log p ≤ 14 * s ^ 2 := by nlinarith
    push_cast; nlinarith [hu hp, mul_le_mul_of_nonneg_left h4 hc.le]
  have hkM : k ≤ M :=
    hk ▸ (Nat.pow_le_pow_right two_pos (by omega)).trans (hM3 Nat.prime_two (by omega))
  obtain ⟨m, hm1, hm2, h3⟩ := exists_good (k := k) (T := 2 * s + 5) (M := M) u
    (by rw [pow_add, pow_mul', ← hk]; nlinarith) (by omega)
    fun p hp hpk => (hM3 hp hpk).trans (by omega)
  have h4 : k / c ≤ log (m + m : ℕ) := (le_log_iff_exp_le (by norm_cast; omega)).2
    (hM1.trans (Nat.cast_le.2 (by omega)))
  have h5 : log (m + m : ℕ) ≤ k / c + log 8 := by
    have h6 : ((m + m : ℕ) : ℝ) ≤ 4 * M := by exact_mod_cast (by omega : m + m ≤ 4 * M)
    rw [log_le_iff_le_exp (by norm_cast; omega), exp_add, exp_log (by norm_num)]
    linarith [one_le_exp (by positivity : 0 ≤ k / c)]
  have hL := (by positivity : 0 < k / c).trans_le h4
  rw [div_le_iff₀ hc] at h4
  rw [← sub_le_iff_le_add, le_div_iff₀ hc] at h5
  have h6 {p : ℕ} (hp : p.Prime) : ((m + k)! * m !).factorization p + u p ≤
      ((m + m)!).factorization p + (k !).factorization p := by
    have h7 := carries hp (h3 p hp) fun h => by
      simp [u, Nat.factorization_factorial_eq_zero_of_lt (by omega : k < p)]
    rw [← Nat.add_choose_mul_factorial_mul_factorial m k,
      ← Nat.add_choose_mul_factorial_mul_factorial m m]
    simp [Nat.factorization_mul, Nat.factorial_ne_zero, Nat.choose_eq_zero_iff]
    omega
  refine ⟨m, k, (Nat.cast_lt.1 h2.1).trans_le (hkM.trans hm1), hk0, hkM.trans hm1,
    lt_of_mul_lt_mul_left (by nlinarith [mul_le_mul_of_nonneg_left h5 hC.le]) hc.le,
    by linarith [mul_lt_mul_of_pos_left hc2 hL], ?_, fun p hp hpK => by simpa [u, hpK] using h6 hp⟩
  refine (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).1 fun p hp => ?_
  rw [Nat.factorization_mul (m + m).factorial_ne_zero k.factorial_ne_zero]
  exact (Nat.le_add_right _ _).trans (h6 hp)

/-- **Erdős problem 728** -/
theorem erdos_728 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ C > (0 : ℝ), ∀ C' > C, ∃ a b n : ℕ, 0 < n ∧ ε * n < a ∧
    ε * n < b ∧ a ! * b ! ∣ n ! * (a + b - n)! ∧
    a + b > n + C * log n ∧ a + b < n + C' * log n := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε C hC C' hC'
  obtain ⟨K, -, h⟩ := main hC hC'
  obtain ⟨m, k, hm, -, -, h1, h2, h3, -⟩ := h 0
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨m + k, m, m + m, by omega, ?_, ?_, by rwa [show m + k + m - (m + m) = k by omega], ?_, ?_⟩
  all_goals push_cast at *; nlinarith [hε.1, hε.2, k.cast_nonneg (α := ℝ)]

/-- If `v_p(d) ≤ v_p(x)`, then `p` does not divide the denominator of `x / d`. -/
lemma factorization_den {p x d : ℕ} (hx : x ≠ 0) (hd : d ≠ 0)
    (h : d.factorization p ≤ x.factorization p) : ((x : ℚ) / d).den.factorization p = 0 := by
  have h1 : ((x : ℚ) / d).den = d / d.gcd x := by
    simp [Rat.natCast_div_eq_divInt, Rat.den_mkRat, hd]
  simp [h1, Nat.factorization_div (Nat.gcd_dvd_left d x), Nat.factorization_gcd hd hx, h]

/-- **Erdős problem 729** -/
theorem erdos_729 : ∀ (C : ℝ) (hC : C > 0), ∃ K ≥ 3, Set.Infinite { T : ℕ × ℕ × ℕ |
    let (a, b, n) := T
    a > 0 ∧ b > 0 ∧ n > 0 ∧ (a : ℝ) + b > n + C * Real.log n ∧ ∀ p, p.Prime → p > K →
      padicValNat p ((n.factorial / (a.factorial * b.factorial) : ℚ).den) = 0 } := by
  intro C hC
  obtain ⟨K, hK, h⟩ := main hC (lt_add_one C)
  refine ⟨K, hK, .of_image (fun T => T.2.2) (Set.infinite_of_forall_exists_gt fun N => ?_)⟩
  obtain ⟨m, k, hm, hk, -, h1, -, -, h2⟩ := h N
  refine ⟨m + m, ⟨(m + k, m, m + m), ⟨by omega, by omega, by omega, by push_cast at *; linarith,
    fun p hp hpK => ?_⟩, rfl⟩, by omega⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact_mod_cast factorization_den (m + m).factorial_ne_zero (by positivity) (h2 p hp hpK)

/-- **Erdős problem 401** -/
theorem erdos_401 : ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧ ∀ (r : ℕ) (hr : 1 ≤ r), {n : ℕ |
    ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧ (a₁ : ℝ) + a₂ > n + f r * Real.log n ∧
      a₁.factorial * a₂.factorial ∣
        n.factorial * (∏ i ∈ Finset.range r, Nat.nth Nat.Prime i) ^ n}.Infinite := by
  choose K _ h using fun C : ℕ => main (C := C + 1) (by positivity) (lt_add_one _)
  let f r := Nat.findGreatest (fun C => K C < r) r
  refine ⟨fun r => f r, tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun C =>
    eventually_atTop.2 ⟨C + K C + 1, fun r hr => Nat.le_findGreatest (by omega) (by omega)⟩),
    fun r _ => Set.infinite_of_forall_exists_gt fun N => ?_⟩
  rcases eq_or_ne (f r) 0 with h0 | h0
  · exact ⟨N + 1, ⟨N + 1, 1, by omega, one_pos, by simp [h0], by simp⟩, by omega⟩
  obtain ⟨m, k, hm, hk, hkm, h1, -, h2, h3⟩ := h (f r) N
  have hP : ∏ i ∈ range r, Nat.nth Nat.Prime i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => (Nat.prime_nth_prime i).ne_zero
  refine ⟨m + m, ⟨m + k, m, by omega, by omega, ?_, (Nat.factorization_prime_le_iff_dvd
    (by positivity) (by positivity)).1 fun p hp => ?_⟩, by omega⟩
  · have := log_natCast_nonneg (m + m)
    push_cast at *; linarith
  rw [Nat.factorization_mul (m + m).factorial_ne_zero (pow_ne_zero _ hP), Nat.factorization_pow]
  by_cases hpP : p ∣ ∏ i ∈ range r, Nat.nth Nat.Prime i
  · have h4 := (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).2 h2 p hp
    rw [Nat.factorization_mul (m + m).factorial_ne_zero k.factorial_ne_zero] at h4
    refine h4.trans (Nat.add_le_add_left ?_ _)
    calc _ ≤ k / (p - 1) := Nat.factorization_factorial_le_div_pred hp k
      _ ≤ (m + m) * 1 := (Nat.div_le_self _ _).trans (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ ((hp.dvd_iff_one_le_factorization hP).1 hpP)
  · refine (h3 p hp ((Nat.findGreatest_of_ne_zero rfl h0).trans_le ?_)).trans (Nat.le_add_right _ _)
    exact (not_lt.1 fun h => hpP (Nat.nth_count hp ▸ dvd_prod_of_mem (Nat.nth Nat.Prime)
      (mem_range.2 h))).trans (Nat.count_le _)

end ErdosFactorial

#print axioms ErdosFactorial.erdos_728
#print axioms ErdosFactorial.erdos_729
#print axioms ErdosFactorial.erdos_401
