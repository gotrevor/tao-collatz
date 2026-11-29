/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import TaoCollatz.Syracuse.ValuationDist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# §5 first-passage machinery (nodes C7/C8 defs)

Paper anchors: Tao 2019 §1.3, §5, (1.18), Proposition 1.11.

Definitions for the first passage of the Syracuse orbit below `x`: `passes`,
`passTime`, `passLoc` (paper `Pass_x`, with the `Syr^∞ := 1` convention), the
log-uniform window `logUnifOdd`, and the constant `alpha` (1.18). The stabilization
proposition (Prop 1.11 — the spine's key input) carries `sorry`.
-/

open scoped ENNReal

namespace TaoCollatz

/-- `T_x(N) < ∞`: the Syracuse orbit of `N` eventually drops to `≤ x`. -/
def passes (x N : ℕ) : Prop := ∃ n, syr^[n] N ≤ x

/-- First passage time `T_x(N)` below `x` (junk `0` if it never passes). -/
noncomputable def passTime (x N : ℕ) : ℕ := sInf {n | syr^[n] N ≤ x}

open Classical in
/-- First passage location `Pass_x(N)`, with the paper's `Syr^∞ := 1` convention. -/
noncomputable def passLoc (x N : ℕ) : ℕ := if passes x N then syr^[passTime x N] N else 1

/-- **Step-back identity for the first passage** (paper (5.17), exact part).  If `N` passes and
`k ≤ T_x(N)`, then stepping the orbit back by `k` steps shifts the first-passage time down by
exactly `k` and leaves the passage *location* unchanged.  This is the pure event-algebra core of
the `B_{n,y}` chain; the orbit *size* estimate `Syr^{k}N ≈ (3/4)^k N` is a separate, analytic fact. -/
theorem passTime_stepback (x N k : ℕ) (hpass : passes x N) (hk : k ≤ passTime x N) :
    passes x (syr^[k] N) ∧ passTime x (syr^[k] N) = passTime x N - k ∧
      passLoc x (syr^[k] N) = passLoc x N := by
  classical
  set T := passTime x N with hT
  have hne : {n | syr^[n] N ≤ x}.Nonempty := hpass
  have hTmem : syr^[T] N ≤ x := Nat.sInf_mem hne
  -- `syr^[i] (syr^[k] N) = syr^[k+i] N`
  have hshift : ∀ i, syr^[i] (syr^[k] N) = syr^[k + i] N := by
    intro i; rw [← Function.iterate_add_apply]; congr 1; omega
  -- passes: witness `i = T - k`
  have hpassM : passes x (syr^[k] N) := by
    refine ⟨T - k, ?_⟩
    rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
  refine ⟨hpassM, ?_, ?_⟩
  · -- passTime x (syr^[k] N) = T - k
    have hMmem : syr^[passTime x (syr^[k] N)] (syr^[k] N) ≤ x :=
      Nat.sInf_mem (show {n | syr^[n] (syr^[k] N) ≤ x}.Nonempty from hpassM)
    have hle1 : passTime x (syr^[k] N) ≤ T - k := by
      apply Nat.sInf_le
      show syr^[T - k] (syr^[k] N) ≤ x
      rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
    have hle2 : T - k ≤ passTime x (syr^[k] N) := by
      have hin : syr^[k + passTime x (syr^[k] N)] N ≤ x := by
        rw [← hshift]; exact hMmem
      have hTle : T ≤ k + passTime x (syr^[k] N) := Nat.sInf_le hin
      omega
    exact Nat.le_antisymm hle1 hle2
  · -- passLoc unchanged
    have hTM : passTime x (syr^[k] N) = T - k := by
      have hMmem : syr^[passTime x (syr^[k] N)] (syr^[k] N) ≤ x :=
        Nat.sInf_mem (show {n | syr^[n] (syr^[k] N) ≤ x}.Nonempty from hpassM)
      have hle1 : passTime x (syr^[k] N) ≤ T - k := by
        apply Nat.sInf_le
        show syr^[T - k] (syr^[k] N) ≤ x
        rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
      have hle2 : T - k ≤ passTime x (syr^[k] N) := by
        have hin : syr^[k + passTime x (syr^[k] N)] N ≤ x := by rw [← hshift]; exact hMmem
        have hTle : T ≤ k + passTime x (syr^[k] N) := Nat.sInf_le hin
        omega
      exact Nat.le_antisymm hle1 hle2
    unfold passLoc
    rw [ite_eq_left hpassM, ite_eq_left hpass, hTM, hshift, show k + (T - k) = T from by omega]

/-- The odd numbers in `[lo, hi]`, as a `Finset` (window support). -/
noncomputable def logWindow (lo hi : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil hi + 1)).filter fun N => N % 2 = 1 ∧ lo ≤ (N : ℝ) ∧ (N : ℝ) ≤ hi

/-- Log-uniform distribution on the odd numbers in `[lo, hi]` (mass `∝ 1/N`);
falls back to `pure 1` when the window is empty. -/
noncomputable def logUnifOdd (lo hi : ℝ) : PMF ℕ :=
  if h : (logWindow lo hi).Nonempty then
    PMF.ofFinset
      (fun N => if N ∈ logWindow lo hi then
          (N : ℝ≥0∞)⁻¹ / ∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹ else 0)
      (logWindow lo hi)
      (by
        -- denominator `D = ∑_{M∈W} M⁻¹` is positive (nonempty window) and finite (odd ⇒ M≠0),
        -- so `∑_{N∈W} N⁻¹/D = D/D = 1`.
        have hnetop : (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) ≠ ∞ := by
          rw [ENNReal.sum_ne_top]
          intro M hM
          rw [ENNReal.inv_ne_top]
          simp only [logWindow, Finset.mem_filter] at hM
          have : M % 2 = 1 := hM.2.1
          simp only [ne_eq, Nat.cast_eq_zero]; omega
        have hne0 : (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) ≠ 0 := by
          obtain ⟨M₀, hM₀⟩ := h
          intro hsum0
          rw [Finset.sum_eq_zero_iff] at hsum0
          have h0 := hsum0 M₀ hM₀
          rw [ENNReal.inv_eq_zero] at h0
          exact ENNReal.natCast_ne_top M₀ h0
        rw [Finset.sum_congr rfl (fun N hN => ite_eq_left hN)]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ENNReal.mul_inv_cancel hne0 hnetop])
      (by intro a ha; rw [ite_eq_right ha])
  else PMF.pure 1

/-- Paper (1.18): the scaling exponent `α = 1.001`. -/
def alpha : ℝ := 1.001

/-- Paper (5.1): `n₀ := ⌊log x / (10 log 2)⌋`, so `2^{n₀} ≍ x^{0.1}`. -/
noncomputable def nZero (x : ℝ) : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊

/-- Paper (5.2): `m₀ := ⌊(α−1)/100 · log x⌋` — the fixed number of backward steps. -/
noncomputable def mZero (x : ℝ) : ℕ := ⌊(alpha - 1) / 100 * Real.log x⌋₊

/-! ### C7 decomposition (route + probe of paper (1.19), §5 pp.20–21)

`first_passage_nonescape` (below) assembles from three named sub-lemmas. This converts the single
C7 sorry into visible, attackable holes and isolates the ONE new analytic brick (the integral test).

**The route** (Tao pp.20–21):
1. `integral_test_logUnif` — ⚠️ **the crux, the only new brick.** The integral test
   `dTV(N_y mod 2^{n'}, Unif) ≪ 2^{-n'}` at `n' = 3 n₀`. It is exactly the hypothesis that
   `valuation_dist` / `valuation_tail` (Prop 1.9 / Lemma 4.1, node C5) **take** — those lemmas do
   not prove it; C7 must supply it for `X = logUnifOdd`.
2. `valSum_lower_tail` — paper (5.5): `ℙ(|ā^{(n₀)}(N_y)| ≤ 1.9 n₀) ≪ x^{-c}`. This is the LOWER-tail
   analogue of `valuation_tail` (which does the upper tail); both consume the integral test via
   `valuation_dist` (5.4) and then `geomHalf_tail_bound` (S3, two-sided).
3. `descent_passes` — the (1.5)/(1.7) descent: if `|ā^{(n₀)}(N_y)| > 1.9 n₀` then
   `Syr^{n₀}(N_y) = O(x^{0.99}) ≤ x`, hence `passes`. Pointwise, over `syr_iterate_key` (C2). -/

/-- **Support extraction for the log-uniform window.**  Any `N` in the support of `logUnifOdd lo hi`
is odd and `≤ hi` (in the nonempty case it lies in `logWindow lo hi`; in the degenerate empty case
the support is the point mass `{1}`, and `1` is odd and `≤ hi` when `hi ≥ 1`). -/
theorem logUnifOdd_support_le {lo hi : ℝ} (hhi : 1 ≤ hi)
    {N : ℕ} (hN : N ∈ (logUnifOdd lo hi).support) : N % 2 = 1 ∧ (N : ℝ) ≤ hi := by
  unfold logUnifOdd at hN
  by_cases h : (logWindow lo hi).Nonempty
  · rw [dite_eq_left h, PMF.mem_support_ofFinset_iff] at hN
    have hw := hN.1
    simp only [logWindow, Finset.mem_filter, Finset.mem_range] at hw
    exact ⟨hw.2.1, hw.2.2.2⟩
  · rw [dite_eq_right h, PMF.mem_support_iff, PMF.pure_apply] at hN
    have hN1 : N = 1 := by by_contra hne; simp [hne] at hN
    subst hN1
    exact ⟨by norm_num, by exact_mod_cast hhi⟩

/-- **Odd-support of the reduced window** — a structural brick of the `intTest_error` dTV reduction.
The pushforward of `logUnifOdd lo hi` under reduction mod `2^{n'}` (`n' ≥ 1`) puts mass `0` on every
EVEN residue: all `N` in the window are odd, and `Nat.cast` to `ZMod (2^{n'})` preserves the low bit
(`(↑N).val % 2 = N % 2`). Hence the dTV against `unifOddMod` collapses to a sum over odd residues.

Note the `.map`-of-a-coercion elaborates (via coercion lifting) to a DOUBLE map `id ∘ cast`, so we
first collapse the identity outer map (`PMF.map_id`) and force the `PMF.map` head (`show`) before
`PMF.map_apply` — otherwise the apply lemmas mis-unify with the identity map (index over `ZMod`). -/
theorem logUnifOdd_map_even_zero {lo hi : ℝ} (hhi : 1 ≤ hi) {n' : ℕ} (hn' : 0 < n')
    (r : ZMod (2 ^ n')) (hr : r.val % 2 = 0) :
    ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r = 0 := by
  rw [show (fun N : ZMod (2 ^ n') => N) = id from rfl, PMF.map_id]
  show (PMF.map (fun N : ℕ => (N : ZMod (2 ^ n'))) (logUnifOdd lo hi)) r = 0
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro N
  split_ifs with hcond
  · by_contra hne
    have hsupp : N ∈ (logUnifOdd lo hi).support := hne
    have hodd : N % 2 = 1 := (logUnifOdd_support_le hhi hsupp).1
    have hval : ((N : ℕ) : ZMod (2 ^ n')).val % 2 = 1 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd N (dvd_pow_self 2 hn'.ne')]; exact hodd
    have hr1 : r.val % 2 = 1 := by rw [hcond]; exact hval
    omega
  · rfl

/-- **Numeric closure for the integral test.**  For `x ≥ 1` and `y ∈ {x^α, x^{α²}}`, the modulus
`2^{3n₀}` (`n₀ = ⌊log x / (10 log 2)⌋`, so `2^{n₀} ≍ x^{0.1}`) gives `2^{3n₀} / y ≤ 2^{-3n₀}`, i.e. the
integral-test error `O(2^{n'}/y)` is `≤ 2^{-n'}`, with room to spare (`2^{6n₀} ≤ x^{0.6} ≤ x^{1.001} ≤ y`).
Mirrors `descent_pow_bounds`; the only transcendental input is `6 n₀ log 2 ≤ 0.6 log x` from
`n₀ · 10 log 2 ≤ log x`. -/
theorem intTest_numeric_atX :
    ∀ x : ℝ, (1 : ℝ) ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (2 : ℝ) ^ (3 * (nZero x : ℝ)) / y ≤ (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) := by
  intro x hx1 y hy
  have hxpos : (0 : ℝ) < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 ≤ Real.log x / (10 * Real.log 2) := by positivity
  have hν_le : (nZero x : ℝ) * (10 * Real.log 2) ≤ Real.log x := by
    have h : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le harg
    exact (le_div_iff₀ (by positivity)).mp h
  have h6le : (2 : ℝ) ^ (6 * (nZero x : ℝ)) ≤ x ^ (0.6 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    nlinarith [hν_le, hlog2, hL0]
  have hy6 : x ^ (0.6 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have h6y : (2 : ℝ) ^ (6 * (nZero x : ℝ)) ≤ y := le_trans h6le hy6
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) h6y
  rw [div_le_iff₀ hypos]
  have hsplit : (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) * (2 : ℝ) ^ (6 * (nZero x : ℝ))
      = (2 : ℝ) ^ (3 * (nZero x : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  calc (2 : ℝ) ^ (3 * (nZero x : ℝ))
      = (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) * (2 : ℝ) ^ (6 * (nZero x : ℝ)) := hsplit.symm
    _ ≤ (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) * y :=
        mul_le_mul_of_nonneg_left h6y (Real.rpow_nonneg (by norm_num) _)

/-- ∃-form of `intTest_numeric_atX` (X-chase: `x₀ := 1`). -/
theorem intTest_numeric :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (2 : ℝ) ^ (3 * (nZero x : ℝ)) / y ≤ (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) :=
  ⟨1, le_refl _, intTest_numeric_atX⟩

/-- **L¹ normalization / telescope lemma** — the pure real-analysis core of the integral-test dTV
reduction.  Let `O` be a finite index set (the odd residues mod `M`), `s r ≥ 0` the raw class masses
`S_r = ∑_{N≡r} 1/N`, and `D = ∑_{r∈O} s r > 0` their total.  If every class mass is within `ε` of a
COMMON target `t` (this is exactly what the per-class integral test supplies: `|S_r − L/M| ≤ ε`), then
the L¹ distance between the normalized law `s r / D` and the UNIFORM law `1/|O|` on `O` is
`≤ 2 ε |O| / D`.

This is the step that turns per-class deviations into a total-variation bound: the shared target `t`
cancels in the average, so `|s r/D − 1/|O|| = |s r − D/|O||/D` with `|s r − D/|O|| ≤ 2ε` (triangle:
`ε` from `|s r − t|` and `ε` from `|D/|O| − t| = |avg deviation| ≤ ε`).  It needs neither the value of
`t` nor the nonnegativity of `s` — only `D = ∑ s` and `D > 0`. -/
theorem l1_normalize_telescope {ι : Type*} (O : Finset ι) (s : ι → ℝ) (D t ε : ℝ)
    (hDpos : 0 < D) (hD : D = ∑ r ∈ O, s r)
    (hdev : ∀ r ∈ O, |s r - t| ≤ ε) :
    ∑ r ∈ O, |s r / D - ((O.card : ℝ))⁻¹| ≤ 2 * ε * (O.card : ℝ) / D := by
  by_cases hcard : O.card = 0
  · rw [Finset.card_eq_zero] at hcard
    simp [hcard]
  set c : ℝ := (O.card : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Nat.pos_of_ne_zero hcard
  -- the average `D/c` is within `ε` of the shared target `t`
  have hDavg : |D / c - t| ≤ ε := by
    have heq : D / c - t = (∑ r ∈ O, (s r - t)) / c := by
      rw [hD, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hc]
      field_simp
    rw [heq, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    calc |∑ r ∈ O, (s r - t)| ≤ ∑ r ∈ O, |s r - t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ O, ε := Finset.sum_le_sum hdev
      _ = ε * c := by rw [Finset.sum_const, nsmul_eq_mul, ← hc]; ring
  -- each class mass is within `2ε` of the average
  have hterm : ∀ r ∈ O, |s r - D / c| ≤ 2 * ε := by
    intro r hr
    calc |s r - D / c| ≤ |s r - t| + |t - D / c| := _root_.abs_sub_le _ _ _
      _ ≤ ε + ε := add_le_add (hdev r hr) (by rw [abs_sub_comm]; exact hDavg)
      _ = 2 * ε := by ring
  -- rewrite each normalized deviation and sum
  have hrw : ∀ r ∈ O, |s r / D - c⁻¹| = |s r - D / c| / D := by
    intro r _
    rw [show s r / D - c⁻¹ = (s r - D / c) / D by field_simp, abs_div, abs_of_pos hDpos]
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_div, div_le_div_iff_of_pos_right hDpos]
  calc ∑ r ∈ O, |s r - D / c| ≤ ∑ _r ∈ O, 2 * ε := Finset.sum_le_sum hterm
    _ = 2 * ε * c := by rw [Finset.sum_const, nsmul_eq_mul, ← hc]; ring

/-- Raw class mass `S_r := ∑_{N ∈ W, N ≡ r (mod 2^{n'})} 1/N` for the log-uniform window
`W = logWindow lo hi`.  The pushforward of `logUnifOdd` mod `2^{n'}` puts real mass `S_r / D` on
residue `r`, where `D = windowMass`. -/
noncomputable def classMass (lo hi : ℝ) (n' : ℕ) (r : ZMod (2 ^ n')) : ℝ :=
  ∑ N ∈ (logWindow lo hi).filter (fun N : ℕ => (N : ZMod (2 ^ n')) = r), (N : ℝ)⁻¹

/-- Total window mass `D := ∑_{N ∈ W} 1/N` (the log-uniform normalizer, in ℝ). -/
noncomputable def windowMass (lo hi : ℝ) : ℝ := ∑ N ∈ logWindow lo hi, (N : ℝ)⁻¹

/-- Apply lemma for `logUnifOdd` in the nonempty-window case: mass `∝ 1/N` on the window. -/
theorem logUnifOdd_apply_of_nonempty {lo hi : ℝ} (h : (logWindow lo hi).Nonempty) (N : ℕ) :
    logUnifOdd lo hi N
      = if N ∈ logWindow lo hi then
          (N : ℝ≥0∞)⁻¹ / (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) else 0 := by
  unfold logUnifOdd
  rw [dite_eq_left h, PMF.ofFinset_apply]

/-- **Pushforward-mass identity** — the class mass glue of the integral-test dTV reduction.  In the
nonempty-window case the reduction `logUnifOdd lo hi` mod `2^{n'}` puts real mass `S_r / D` on residue
`r` (`S_r = classMass`, `D = windowMass`).  This is what lets `l1_normalize_telescope` consume the
per-class masses. -/
theorem map_res_apply_toReal {lo hi : ℝ} (h : (logWindow lo hi).Nonempty) {n' : ℕ}
    (r : ZMod (2 ^ n')) :
    (((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r).toReal
      = classMass lo hi n' r / windowMass lo hi := by
  -- odd ⇒ every window element is nonzero (needed for `toReal` of `(N)⁻¹`)
  have hne : ∀ N ∈ logWindow lo hi, (N : ℝ≥0∞) ≠ 0 := by
    intro N hN
    simp only [logWindow, Finset.mem_filter] at hN
    have : N % 2 = 1 := hN.2.1
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  -- ENNReal pushforward value: `S_r^{en} / D^{en}`
  have hmap : ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r
      = (∑ N ∈ (logWindow lo hi).filter (fun N : ℕ => (N : ZMod (2 ^ n')) = r), (N : ℝ≥0∞)⁻¹)
          / (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) := by
    rw [show (fun N : ZMod (2 ^ n') => N) = id from rfl, PMF.map_id]
    show (PMF.map (fun N : ℕ => (N : ZMod (2 ^ n'))) (logUnifOdd lo hi)) r = _
    rw [PMF.map_apply]
    rw [tsum_eq_sum (s := logWindow lo hi) (fun N hN => by
      rw [logUnifOdd_apply_of_nonempty h, ite_eq_right hN]; split_ifs <;> rfl)]
    -- ENNReal has no `sum_div`; push the normalizer as `* D⁻¹` instead.
    rw [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun N hN => ?_
    rw [logUnifOdd_apply_of_nonempty h, ite_eq_left hN]
    by_cases hc : (N : ZMod (2 ^ n')) = r
    · rw [ite_eq_left hc.symm, ite_eq_left hc, div_eq_mul_inv]
    · rw [ite_eq_right (fun hh => hc hh.symm), ite_eq_right hc, zero_mul]
  rw [hmap, ENNReal.toReal_div]
  congr 1
  · rw [ENNReal.toReal_sum fun N hN => by
      rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
      exact fun h0 => hne N (Finset.mem_of_mem_filter N hN) (by simp [h0])]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [ENNReal.toReal_sum fun M hM => by
      rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
      exact fun h0 => hne M hM (by simp [h0])]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Casting an odd `N` to `ZMod (2^{n'})` (`n' ≥ 1`) preserves the low bit. -/
theorem cast_val_odd {n' : ℕ} (hn' : 0 < n') {N : ℕ} (hN : N % 2 = 1) :
    ((N : ZMod (2 ^ n')).val) % 2 = 1 := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd N (dvd_pow_self 2 hn'.ne')]; exact hN

/-- **Partition identity**: summing the class masses over the odd residues recovers the total window
mass `D`.  Every window element is odd, so its reduction lands in an odd residue class, and the odd
residues partition the window (`Finset.sum_fiberwise_of_maps_to`). -/
theorem windowMass_eq_sum_classMass {lo hi : ℝ} {n' : ℕ} (hn' : 0 < n') :
    windowMass lo hi
      = ∑ r ∈ Finset.univ.filter (fun r : ZMod (2 ^ n') => r.val % 2 = 1),
          classMass lo hi n' r := by
  classical
  have : NeZero (2 ^ n') := ⟨by positivity⟩
  unfold windowMass classMass
  refine (Finset.sum_fiberwise_of_maps_to (fun N hN => ?_) _).symm
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, cast_val_odd hn' ?_⟩
  simp only [logWindow, Finset.mem_filter] at hN
  exact hN.2.1

/-- **The dTV even/odd split** — assembles the integral-test reduction.  Given a per-class deviation
bound `|S_r − t| ≤ ε` uniform over the odd residues (this is what `intTest_class_dev` supplies via the
integral test), the total-variation distance of the reduced log-uniform window from `unifOddMod`
telescopes to `2 ε · 2^{n'−1} / D`.  Even residues carry no mass on either side, so the sum collapses
to the odd residues, where `l1_normalize_telescope` finishes. -/
theorem intTest_dTV_le {lo hi : ℝ} (hhi : 1 ≤ hi) (hne : (logWindow lo hi).Nonempty)
    {n' : ℕ} (hn' : 0 < n') {t ε : ℝ} (hDpos : 0 < windowMass lo hi)
    (hdev : ∀ r : ZMod (2 ^ n'), r.val % 2 = 1 → |classMass lo hi n' r - t| ≤ ε) :
    PMF.dTV ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n')
      ≤ 2 * ε * ((2 ^ (n' - 1) : ℕ) : ℝ) / windowMass lo hi := by
  classical
  have : NeZero (2 ^ n') := ⟨by positivity⟩
  set O : Finset (ZMod (2 ^ n')) := Finset.univ.filter (fun r => r.val % 2 = 1) with hOdef
  have hcard : O.card = 2 ^ (n' - 1) := card_odd_zmod_two_pow n' hn'
  -- the uniform mass on an odd residue in `ℝ`
  have hu : ((2 ^ (n' - 1) : ℝ≥0∞)⁻¹).toReal = (O.card : ℝ)⁻¹ := by
    rw [hcard, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  -- Step 1: dTV collapses to the odd residues
  have hdtv : PMF.dTV ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n')
      = ∑ r ∈ O, |classMass lo hi n' r / windowMass lo hi - (O.card : ℝ)⁻¹| := by
    unfold PMF.dTV
    rw [tsum_fintype,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : ZMod (2 ^ n') => r.val % 2 = 1),
      ← hOdef]
    have heven : ∑ r ∈ Finset.univ.filter (fun r : ZMod (2 ^ n') => ¬ r.val % 2 = 1),
        |(((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r).toReal
          - (unifOddMod n' r).toReal| = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hre : r.val % 2 = 0 := by omega
      rw [logUnifOdd_map_even_zero hhi hn' r hre, unifOddMod_apply_of_pos n' hn' r, ite_eq_right (by omega)]
      simp
    rw [heven, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    rw [map_res_apply_toReal hne r, unifOddMod_apply_of_pos n' hn' r, ite_eq_left hr.2, hu]
  rw [hdtv]
  calc ∑ r ∈ O, |classMass lo hi n' r / windowMass lo hi - (O.card : ℝ)⁻¹|
      ≤ 2 * ε * (O.card : ℝ) / windowMass lo hi :=
        l1_normalize_telescope O (classMass lo hi n') (windowMass lo hi) t ε hDpos
          (windowMass_eq_sum_classMass hn') (fun r hr => hdev r ((Finset.mem_filter.mp hr).2))
    _ = 2 * ε * ((2 ^ (n' - 1) : ℕ) : ℝ) / windowMass lo hi := by rw [hcard]

/- **The integral-test error estimate** — the analytic heart of C7, and the ONE remaining new brick.
For the log-uniform odd window `N_y ∈ [y, y^α]`, the total-variation distance of its reduction mod
`2^{3n₀}` from the uniform law on odd residues is `≪ 2^{3n₀}/y` (the raw integral-test error, before the
numeric closure `intTest_numeric` converts `2^{3n₀}/y` to `≤ 2^{-3n₀}`).

**Proof owed** (the elementary integral test — NOT dynamical equidistribution, which mathlib lacks; this
uses machinery mathlib HAS). Route (see `PENDING_WORK` "C7 integral test — attack plan"):
* `PMF.map_apply` ⟹ the pushforward mass on residue `r` is `S_r/D`, `S_r := ∑_{N≡r} 1/N`, `D := ∑_{N∈W} 1/N`;
  all `N∈W` odd ⇒ supported on odd residues, so `dTV = (1/D) ∑_{r odd} |S_r − 2D/M|` (`M := 2^{3n₀}`);
* per odd class, `S_r = (1/M)·log(y^α/y) + O(1/y)` via `AntitoneOn.sum_le_integral` /
  `AntitoneOn.integral_le_sum` on `t ↦ 1/t` over the AP (step `M`) + `integral_inv` (`∫ 1/t = log`), and
  `D = ½·log(y^α/y) + O(1/y)` likewise (odds are half); AP counts via `Nat.Ioc_filter_modEq_card`;
* summing the `M/2` odd classes and dividing by `D ≥ c·log y` gives `dTV ≤ C·M/y = C·2^{3n₀}/y`. -/
/-- The `nZero_pos_of_large` cutoff (big-C campaign, X-chase: step-2 threshold half). -/
noncomputable def X_nZeroPos : ℝ := 2 ^ 11

theorem one_le_X_nZeroPos : 1 ≤ X_nZeroPos := by unfold X_nZeroPos; norm_num

/-- `nZero x = ⌊log x / (10 log 2)⌋ ≥ 1` once `x ≥ 2^{11}` — cutoff-pinned ∀-form
(big-C campaign, X-chase). -/
theorem nZero_pos_atX : ∀ x : ℝ, X_nZeroPos ≤ x → 0 < nZero x := by
  rw [show X_nZeroPos = 2 ^ 11 from rfl]
  intro x hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold nZero
  rw [Nat.floor_pos, le_div_iff₀ (by positivity)]
  have hmono : Real.log ((2 : ℝ) ^ 11) ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Real.log_pow] at hmono
  push_cast at hmono
  nlinarith [hmono, hlog2]

/-- `nZero x = ⌊log x / (10 log 2)⌋ ≥ 1` once `x ≥ 2^{11}`, so `3 n₀ ≥ 1` and the modulus `2^{3n₀}`
is nontrivial.  Delegates to `nZero_pos_atX` (X-chase: `x₀ := X_nZeroPos`). -/
theorem nZero_pos_of_large : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → 0 < nZero x :=
  ⟨X_nZeroPos, one_le_X_nZeroPos, nZero_pos_atX⟩

/-- The shared cutoff of the four window-arithmetic nodes (`classMass_ap_form`,
`intTest_D_lower`, `windowMass_estimate`, `logWindow_nonempty`) — their witnesses are
the identical expression `max X_nZeroPos 2^2000` (big-C campaign, X-chase). -/
noncomputable def X_windowBase : ℝ := max X_nZeroPos ((2 : ℝ) ^ (2000 : ℝ))

/-- **Harmonic AP sum-vs-integral bound** (the reusable core of the integral test).  For an arithmetic
progression `a, a+M, a+2M, …` of `n` positive terms, the sum `∑ 1/(a+Mi)` differs from the integral
`M⁻¹·log((a+Mn)/a)` by at most `1/a` (the first term).  This is the two-sided integral test:
`∑ f(i+1) ≤ ∫ f ≤ ∑ f(i)` for `f` antitone, with the gap telescoping to `f(0) − f(n) ≤ 1/a`. -/
theorem harmonic_ap_integral_bound {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (n : ℕ) :
    |(∑ i ∈ Finset.range n, (a + M * i)⁻¹) - M⁻¹ * Real.log ((a + M * n) / a)| ≤ a⁻¹ := by
  set f : ℝ → ℝ := fun x => (a + M * x)⁻¹ with hf
  -- antitonicity of `f` on `[0, n]`
  have hAnti : AntitoneOn f (Set.Icc (0 : ℝ) (0 + (n : ℝ))) := by
    intro u hu v hv huv
    have hpu : 0 < a + M * u := by have := hu.1; positivity
    have hle : a + M * u ≤ a + M * v := by nlinarith [hM.le]
    exact inv_anti₀ hpu hle
  -- the integral value
  have hInt : (∫ x in (0 : ℝ)..(0 + (n : ℝ)), f x) = M⁻¹ * Real.log ((a + M * n) / a) := by
    have hsub : (∫ x in (0 : ℝ)..(n : ℝ), (a + M * x)⁻¹)
        = M⁻¹ • ∫ x in (a + M * 0)..(a + M * (n : ℝ)), x⁻¹ :=
      intervalIntegral.integral_comp_add_mul (f := fun t => t⁻¹) hM.ne' a
    have hmem : (0 : ℝ) ∉ Set.uIcc (a + M * 0) (a + M * (n : ℝ)) := by
      intro hc
      rw [Set.mem_uIcc] at hc
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [ha, hM.le, hn0]
    rw [zero_add]
    simp only [hf]
    rw [hsub, integral_inv hmem, smul_eq_mul, mul_zero, add_zero]
  -- the two integral-test inequalities, normalized to `(a + M * i)⁻¹`
  have h1 := AntitoneOn.sum_le_integral hAnti
  have h2 := AntitoneOn.integral_le_sum hAnti
  rw [hInt] at h1 h2
  simp only [hf, zero_add, Nat.cast_add, Nat.cast_one] at h1 h2
  set S := ∑ i ∈ Finset.range n, (a + M * (i : ℝ))⁻¹ with hSdef
  -- telescoping bound on `S − ∑ f(i+1)`
  have htel := Finset.sum_range_sub' (fun i : ℕ => (a + M * (i : ℝ))⁻¹) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero] at htel
  have hSminus : S - (∑ i ∈ Finset.range n, (a + M * ((i : ℝ) + 1))⁻¹) = a⁻¹ - (a + M * (n : ℝ))⁻¹ := by
    rw [hSdef, ← Finset.sum_sub_distrib]; exact htel
  have hpos_end : 0 ≤ (a + M * (n : ℝ))⁻¹ := by positivity
  have hainv : (0 : ℝ) ≤ a⁻¹ := by positivity
  -- assemble: `0 ≤ S − I ≤ a⁻¹`
  rw [abs_le]
  constructor <;> nlinarith [h1, h2, hSminus, hpos_end, hainv]

/- **Per-class integral test** (Tao pp.20, "a routine application of the integral test") — the ONE
genuinely-analytic brick remaining in C7.  For the log-uniform odd window `[y, y^α]`, the class masses
`S_r = ∑_{N ≡ r} 1/N` at modulus `2^{3n₀}` are all within `c/y` of a COMMON target `t` (`= L/M` with
`L = ∫_y^{y^α} dt/t`).  Owed: comparison of `∑_{N≡r} 1/N` to `∫ dt/t` per arithmetic progression via
`AntitoneOn.sum_le_integral` / `AntitoneOn.integral_le_sum` on `t ↦ 1/t` + `integral_inv`; the
discretization and endpoint-alignment errors are each `≤ 1/y`, so the per-class error is `O(1/y)`. -/
/-- **Window arithmetic** — for `x ≥ 2^2000` and `y ∈ {x^α, x^{α²}}`, the modulus `M = 2^{3n₀}`
satisfies `M ≤ y` and the interval `[y, y^α]` has room to spare: `2y ≤ y^α` (so `y^α − y ≥ y ≥ M`).
The one analytic input to the three C7 counting lemmas: `2^{3n₀} ≍ x^{0.3}` is dwarfed by
`y ≍ x^{1.001}`. -/
theorem window_arith {x : ℝ} (hx : (2:ℝ) ^ (2000:ℝ) ≤ x) {y : ℝ}
    (hy : y = x ^ alpha ∨ y = x ^ alpha ^ 2) :
    ((2 ^ (3 * nZero x) : ℕ) : ℝ) ≤ y ∧ 2 * y ≤ y ^ alpha := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1le2000 : (1:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) := by
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx1 : (1:ℝ) ≤ x := le_trans h1le2000 hx
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hxbig : (2:ℝ) ^ (1000:ℝ) ≤ x := by
    refine le_trans ?_ hx
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hyx : x ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy1 : (1:ℝ) ≤ y := le_trans hx1 hyx
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hybig : (2:ℝ) ^ (1000:ℝ) ≤ y := le_trans hxbig hyx
  constructor
  · refine le_trans ?_ hyx
    have hcast : ((2 ^ (3 * nZero x) : ℕ) : ℝ) = (2:ℝ) ^ (3 * nZero x) := by push_cast; ring
    rw [hcast]
    have hMr0 : (0:ℝ) < (2:ℝ) ^ (3 * nZero x) := by positivity
    rw [← Real.log_le_log_iff hMr0 hx0, Real.log_pow]
    have hlogx0 : (0:ℝ) ≤ Real.log x := Real.log_nonneg hx1
    have hfloor : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le (by positivity)
    have hk : ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) := by push_cast; ring
    rw [hk]
    have hstep : 3 * (nZero x : ℝ) * Real.log 2 ≤ 3 * (Real.log x / (10 * Real.log 2)) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hlog2.le; linarith [hfloor]
    calc 3 * (nZero x : ℝ) * Real.log 2
        ≤ 3 * (Real.log x / (10 * Real.log 2)) * Real.log 2 := hstep
      _ = 3 / 10 * Real.log x := by field_simp
      _ ≤ Real.log x := by linarith [hlogx0]
  · have hsplit : y ^ alpha = y * y ^ (alpha - 1) := by
      have h := Real.rpow_add hy0 1 (alpha - 1)
      rw [Real.rpow_one, show (1:ℝ) + (alpha - 1) = alpha by ring] at h
      exact h
    have hge2 : (2:ℝ) ≤ y ^ (alpha - 1) := by
      have := Real.rpow_le_rpow (by positivity) hybig (by unfold alpha; norm_num : (0:ℝ) ≤ alpha - 1)
      refine le_trans ?_ this
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (1000:ℝ) * (alpha - 1) = 1 by unfold alpha; norm_num, Real.rpow_one]
    calc 2 * y = y * 2 := by ring
      _ ≤ y * y ^ (alpha - 1) := by apply mul_le_mul_of_nonneg_left hge2 hy0.le
      _ = y ^ alpha := hsplit.symm

/-- **AP-reindexing bridge** (the ONE remaining hole under `intTest_class_dev`).  For large `x` and an
odd residue `r`, the class `{N ∈ [y, y^α] : N ≡ r (mod 2^{3n₀})}` is an arithmetic progression: its
first element `a ∈ [y, y+M)` (`M = 2^{3n₀}`), it has `count ≥ 1` terms `a, a+M, …, a+M(count−1)`, and
its one-past-the-end `a + M·count ∈ (y^α, y^α+M]`.  Hence `classMass = ∑_{i<count} 1/(a+Mi)`.

Owed: the interval `[y, y^α]` has length `y^α − y ≫ M`, so every residue class is hit; the finset
`(logWindow …).filter (·≡r)` equals `(range count).image (a + M·)` with `a` the least class member
`≥ y` — an `AP ↔ image` bijection (`Nat.Ioc_filter_modEq_card` counts it; the sum needs `sum_image`
with injectivity of `i ↦ a + Mi`). -/
theorem classMass_ap_form_atX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        ∃ a count : ℕ, 1 ≤ count ∧
          classMass y (y ^ alpha) (3 * nZero x) r
            = ∑ i ∈ Finset.range count,
                ((a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (i : ℝ))⁻¹ ∧
          (y : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) < y + ((2 ^ (3 * nZero x) : ℕ) : ℝ) ∧
          y ^ alpha < (a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (count : ℝ) ∧
          (a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (count : ℝ) ≤ y ^ alpha
            + ((2 ^ (3 * nZero x) : ℕ) : ℝ) := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hnz : 0 < nZero x := hzpos x hxz
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by
    simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  set n' : ℕ := 3 * nZero x with hn'def
  intro r hr
  have hn'pos : 0 < n' := by omega
  have hMpos : 0 < 2 ^ n' := by positivity
  have hM2 : 2 ≤ 2 ^ n' := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n' := Nat.pow_le_pow_right (by norm_num) hn'pos
  have : NeZero (2 ^ n') := ⟨by positivity⟩
  have hMdvd2 : 2 ∣ 2 ^ n' := dvd_pow_self 2 hn'pos.ne'
  -- reals
  have hy2 : (2:ℝ) ≤ y := le_trans (by exact_mod_cast hM2) hMy
  have hy0 : (0:ℝ) < y := by linarith
  have hyα0 : (0:ℝ) ≤ y ^ alpha := by linarith [h2y]
  -- interval endpoints
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊y ^ alpha⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ y ^ alpha := Nat.floor_le hyα0
  have hyhi_lt : y ^ alpha < (yhi : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_ylo : 2 ^ n' ≤ ylo := by exact_mod_cast le_trans hMy hylo_ge
  -- residue
  set ρ : ℕ := r.val with hρdef
  have hρlt : ρ < 2 ^ n' := ZMod.val_lt r
  have hρodd : ρ % 2 = 1 := by rw [hρdef]; exact hr
  -- ZMod ↔ mod bridge
  have hZbridge : ∀ N : ℕ, ((N : ZMod (2 ^ n')) = r) ↔ N % (2 ^ n') = ρ := by
    intro N
    rw [show r = ((ρ : ℕ) : ZMod (2 ^ n')) from (ZMod.natCast_zmod_val r).symm,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hρlt]
  -- least class element ≥ ylo (the AP start `a`)
  have hex : ∃ N, ylo ≤ N ∧ N % (2 ^ n') = ρ := by
    refine ⟨ρ + 2 ^ n' * ylo, ?_, ?_⟩
    · exact le_trans (Nat.le_mul_of_pos_left ylo hMpos) (Nat.le_add_left _ _)
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρlt]
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, hamod⟩ : ylo ≤ a ∧ a % (2 ^ n') = ρ := Nat.find_spec hex
  have ha_lt : a < ylo + 2 ^ n' := by
    by_contra hcon
    push Not at hcon
    have hle : 2 ^ n' ≤ a := by omega
    have hre : a - 2 ^ n' + 2 ^ n' = a := Nat.sub_add_cancel hle
    have h2 : (a - 2 ^ n') % (2 ^ n') = ρ := by
      rw [← Nat.add_mod_right (a - 2 ^ n') (2 ^ n'), hre]; exact hamod
    exact Nat.find_min hex (show a - 2 ^ n' < a by omega) ⟨by omega, h2⟩
  -- `a < y + M` (real)
  have haR : (a : ℝ) < y + (2 ^ n' : ℕ) := by
    have h1 : (a : ℝ) + 1 ≤ (ylo : ℝ) + (2 ^ n' : ℕ) := by exact_mod_cast ha_lt
    push_cast at h1 ⊢
    linarith
  have haleyα : (a : ℝ) < y ^ alpha := by
    have hle : ((2 ^ n' : ℕ) : ℝ) ≤ y := hMy
    push_cast at haR hle
    nlinarith [h2y]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  -- the AP length `count`
  set count : ℕ := (yhi - a) / (2 ^ n') + 1 with hcountdef
  have hcount1 : 1 ≤ count := Nat.le_add_left 1 _
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 ^ n' * i = a + 2 ^ n' * j → i = j := by
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hMpos (Nat.add_left_cancel h)
  -- the class finset IS the arithmetic progression `{a + M·i : i < count}`
  have hFeq : (logWindow y (y ^ alpha)).filter (fun N : ℕ => (N : ZMod (2 ^ n')) = r)
      = (Finset.range count).image (fun i => a + 2 ^ n' * i) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, logWindow,
      Nat.lt_add_one_iff, hZbridge]
    constructor
    · rintro ⟨⟨_, hNodd, hNy, hNyα⟩, hNmod⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNmod⟩
      have hdvd : 2 ^ n' ∣ N - a := (Nat.modEq_iff_dvd' haN).mp (by
        show a % (2 ^ n') = N % (2 ^ n'); rw [hamod, hNmod])
      refine ⟨(N - a) / (2 ^ n'), ?_, ?_⟩
      · have : (N - a) / (2 ^ n') ≤ (yhi - a) / (2 ^ n') :=
          Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · rw [Nat.mul_div_cancel' hdvd]; omega
    · rintro ⟨i, hi, rfl⟩
      have hmod : (a + 2 ^ n' * i) % (2 ^ n') = ρ := by
        rw [Nat.add_mul_mod_self_left]; exact hamod
      have hle_yhi : a + 2 ^ n' * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / (2 ^ n') := by omega
        have hmul : 2 ^ n' * i ≤ yhi - a := by
          calc 2 ^ n' * i ≤ 2 ^ n' * ((yhi - a) / (2 ^ n')) := Nat.mul_le_mul_left _ hile
            _ = (yhi - a) / (2 ^ n') * (2 ^ n') := by ring
            _ ≤ yhi - a := Nat.div_mul_le_self _ _
        omega
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · have h1 : a + 2 ^ n' * i ≤ ⌊y ^ alpha⌋₊ := hle_yhi
        have h2 : ⌊y ^ alpha⌋₊ ≤ ⌈y ^ alpha⌉₊ := Nat.floor_le_ceil _
        omega
      · have hmodeq : (a + 2 ^ n' * i) ≡ ρ [MOD 2 ^ n'] := by
          show (a + 2 ^ n' * i) % (2 ^ n') = ρ % (2 ^ n')
          rw [hmod, Nat.mod_eq_of_lt hρlt]
        have hmod2 := hmodeq.of_dvd hMdvd2
        show (a + 2 ^ n' * i) % 2 = 1
        have h2 : (a + 2 ^ n' * i) % 2 = ρ % 2 := hmod2
        rw [h2, hρodd]
      · have hya : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
        push_cast
        have h2 : (0:ℝ) ≤ (2:ℝ) ^ n' * (i : ℝ) := by positivity
        linarith [hya, h2]
      · have hle2 : (a + 2 ^ n' * i : ℕ) ≤ yhi := hle_yhi
        have hcast : ((a + 2 ^ n' * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcast]
      · rw [hmod]
  -- the two `count`-endpoint bounds (nat, then cast)
  have hcount_upper : yhi < a + 2 ^ n' * count := by
    have hkey : yhi - a < 2 ^ n' * count := by
      have hdm := Nat.div_add_mod (yhi - a) (2 ^ n')
      have hmlt := Nat.mod_lt (yhi - a) hMpos
      have hexp : 2 ^ n' * count = 2 ^ n' * ((yhi - a) / (2 ^ n')) + 2 ^ n' := by
        rw [hcountdef]; ring
      omega
    omega
  have hcount_lower : a + 2 ^ n' * count ≤ yhi + 2 ^ n' := by
    have hmul : 2 ^ n' * ((yhi - a) / (2 ^ n')) ≤ yhi - a := by
      calc 2 ^ n' * ((yhi - a) / (2 ^ n')) = (yhi - a) / (2 ^ n') * (2 ^ n') := by ring
        _ ≤ yhi - a := Nat.div_mul_le_self _ _
    have hexp : 2 ^ n' * count = 2 ^ n' * ((yhi - a) / (2 ^ n')) + 2 ^ n' := by rw [hcountdef]; ring
    omega
  -- assemble the witness
  refine ⟨a, count, hcount1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [classMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i _; push_cast; ring_nf
  · exact le_trans hylo_ge (by exact_mod_cast haylo)
  · have hMcast : ((2 ^ n' : ℕ) : ℝ) = (2:ℝ) ^ n' := by push_cast; ring
    rw [hMcast]; rw [hMcast] at haR; exact haR
  · have hnat : yhi + 1 ≤ a + 2 ^ n' * count := hcount_upper
    have hcast : ((a + 2 ^ n' * count : ℕ) : ℝ) = (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) := by
      push_cast; ring
    have hge : (yhi : ℝ) + 1 ≤ (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) := by
      rw [← hcast]; exact_mod_cast hnat
    linarith [hyhi_lt]
  · have hcast : ((a + 2 ^ n' * count : ℕ) : ℝ) = (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) := by
      push_cast; ring
    have hle3 : (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) ≤ (yhi : ℝ) + ((2 ^ n' : ℕ) : ℝ) := by
      rw [← hcast]; push_cast; exact_mod_cast hcount_lower
    linarith [hyhi_le]

/-- ∃-form of `classMass_ap_form_atX` (X-chase: `x₀ := X_windowBase`). -/
theorem classMass_ap_form :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        ∃ a count : ℕ, 1 ≤ count ∧
          classMass y (y ^ alpha) (3 * nZero x) r
            = ∑ i ∈ Finset.range count,
                ((a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (i : ℝ))⁻¹ ∧
          (y : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) < y + ((2 ^ (3 * nZero x) : ℕ) : ℝ) ∧
          y ^ alpha < (a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (count : ℝ) ∧
          (a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (count : ℝ) ≤ y ^ alpha
            + ((2 ^ (3 * nZero x) : ℕ) : ℝ) :=
  ⟨X_windowBase, classMass_ap_form_atX⟩

/-- The `intTest_class_dev` cutoff (X-chase). -/
noncomputable def X_intTestDev : ℝ := max X_windowBase 1

theorem intTest_class_dev_atCX :
    ∀ x : ℝ, X_intTestDev ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∃ t : ℝ, ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        |classMass y (y ^ alpha) (3 * nZero x) r - t| ≤ 2 / y := by
  have hbridge := classMass_ap_form_atX
  set x₀b : ℝ := X_windowBase with hx₀bdef
  rw [show X_intTestDev = max x₀b 1 from rfl]
  intro x hx y hy
  have hxb : x₀b ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  -- `y ≥ 1`, `y^α ≥ y`, positivity
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hyα_ge : y ≤ y ^ alpha := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ alpha := Real.rpow_le_rpow_of_exponent_le hy1 (by unfold alpha; norm_num)
  have hyαpos : (0 : ℝ) < y ^ alpha := lt_of_lt_of_le hypos hyα_ge
  -- modulus `M = 2^{3n₀}` as a real, `M ≥ 1`
  set M : ℝ := ((2 ^ (3 * nZero x) : ℕ) : ℝ) with hMdef
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast Nat.one_le_two_pow
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  refine ⟨M⁻¹ * Real.log (y ^ alpha / y), fun r hr => ?_⟩
  obtain ⟨a, count, hcount, hsum, hay, hayM, hlo, hhi⟩ := hbridge x hxb y hy r hr
  rw [← hMdef] at hsum hayM hlo hhi
  rw [hsum]
  set P : ℝ := (a : ℝ) + M * (count : ℝ) with hPdef
  have hApos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hypos hay
  have hPpos : (0 : ℝ) < P := lt_trans hyαpos hlo
  -- harmonic-sum ↔ integral bound (discretization ≤ 1/a ≤ 1/y)
  have hharm := harmonic_ap_integral_bound hApos hMpos count
  rw [← hPdef] at hharm
  have hinv_a : (a : ℝ)⁻¹ ≤ 1 / y := by
    rw [one_div]; exact inv_anti₀ hypos hay
  -- reconciliation: |M⁻¹ log(P/a) − M⁻¹ log(y^α/y)| ≤ 1/y
  have hrecon : |M⁻¹ * Real.log (P / (a : ℝ)) - M⁻¹ * Real.log (y ^ alpha / y)| ≤ 1 / y := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M⁻¹)]
    rw [Real.log_div hPpos.ne' hApos.ne', Real.log_div hyαpos.ne' hypos.ne']
    -- D = (log P − log a) − (log y^α − log y) = (log P − log y^α) + (log y − log a)
    have hlogP : Real.log P - Real.log (y ^ alpha) ≤ M / y ^ alpha := by
      have h1 : Real.log (P / y ^ alpha) ≤ P / y ^ alpha - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hPpos.ne' hyαpos.ne'] at h1
      have h2 : P / y ^ alpha - 1 = (P - y ^ alpha) / y ^ alpha := by field_simp
      rw [h2] at h1
      refine h1.trans ?_
      rw [div_le_div_iff_of_pos_right hyαpos]; linarith [hhi]
    have hlogP0 : 0 ≤ Real.log P - Real.log (y ^ alpha) := by
      have := Real.log_le_log hyαpos (le_of_lt hlo); linarith
    have hlogA : Real.log (a : ℝ) - Real.log y ≤ M / y := by
      have h1 : Real.log ((a : ℝ) / y) ≤ (a : ℝ) / y - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hApos.ne' hypos.ne'] at h1
      have h2 : (a : ℝ) / y - 1 = ((a : ℝ) - y) / y := by field_simp
      rw [h2] at h1
      refine h1.trans ?_
      rw [div_le_div_iff_of_pos_right hypos]; linarith [hayM]
    have hlogA0 : 0 ≤ Real.log (a : ℝ) - Real.log y := by
      have := Real.log_le_log hypos hay; linarith
    have hMyα : M / y ^ alpha ≤ M / y := div_le_div_of_nonneg_left hMpos.le hypos hyα_ge
    have hDbound : |Real.log P - Real.log (a : ℝ) - (Real.log (y ^ alpha) - Real.log y)| ≤ M / y := by
      rw [abs_le]; constructor <;> nlinarith [hlogP, hlogP0, hlogA, hlogA0, hMyα]
    calc M⁻¹ * |Real.log P - Real.log (a : ℝ) - (Real.log (y ^ alpha) - Real.log y)|
        ≤ M⁻¹ * (M / y) := by
          apply mul_le_mul_of_nonneg_left hDbound (by positivity)
      _ = 1 / y := by field_simp
  -- assemble via triangle inequality
  calc |(∑ i ∈ Finset.range count, ((a : ℝ) + M * (i : ℝ))⁻¹) - M⁻¹ * Real.log (y ^ alpha / y)|
      ≤ |(∑ i ∈ Finset.range count, ((a : ℝ) + M * (i : ℝ))⁻¹) - M⁻¹ * Real.log (P / (a : ℝ))|
          + |M⁻¹ * Real.log (P / (a : ℝ)) - M⁻¹ * Real.log (y ^ alpha / y)| := abs_sub_le _ _ _
    _ ≤ (a : ℝ)⁻¹ + 1 / y := add_le_add hharm hrecon
    _ ≤ 1 / y + 1 / y := by linarith [hinv_a]
    _ = 2 / y := by ring

/-- ∃-form of `intTest_class_dev_atCX` (X-chase: `x₀ := X_intTestDev`). -/
theorem intTest_class_dev_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∃ t : ℝ, ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        |classMass y (y ^ alpha) (3 * nZero x) r - t| ≤ 2 / y :=
  ⟨X_intTestDev, intTest_class_dev_atCX⟩

/-- Original ∃-form of the per-class deviation: delegates to `intTest_class_dev_atC`
(big-C campaign, step 2: `c := 2`, cutoff existential via `classMass_ap_form`). -/
theorem intTest_class_dev :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∃ t : ℝ, ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        |classMass y (y ^ alpha) (3 * nZero x) r - t| ≤ c / y :=
  ⟨2, by norm_num, intTest_class_dev_atC⟩

/-- **Window normalizer lower bound** — `D = ∑_{N ∈ [y,y^α] odd} 1/N` exceeds a positive constant for
large `x`.  (In fact `D ≍ (α−1)/2 · log y → ∞`; a constant `1/2` suffices for the reduction, since
`dTV = (1/D)·O(2^{3n₀}/y)` and dividing by any positive constant preserves the decay.)  Owed:
one-class `AntitoneOn.integral_le_sum` on the odds gives `D ≥ (1/2)∫ − O(1/y)`. -/
theorem intTest_D_lower_atCX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (1/8 : ℝ) ≤ windowMass y (y ^ alpha) := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hnz : 0 < nZero x := hzpos x hxz
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  -- y is huge: y ≥ 8
  have hx1 : (1:ℝ) ≤ x := by
    refine le_trans ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hxy : x ≤ y := by
    rcases hyset with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy8 : (8:ℝ) ≤ y := by
    refine le_trans ?_ (le_trans hx2000 hxy)
    have h1 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2] at h1; exact h1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by norm_num) hy8
  -- make `y ^ alpha` a genuinely opaque variable (`linarith` chokes on the decimal `alpha`, and it
  -- unfolds a `set` let-binding, so introduce the variable via an existential instead)
  obtain ⟨Yα, hYα⟩ : ∃ Y : ℝ, y ^ alpha = Y := ⟨y ^ alpha, rfl⟩
  rw [hYα] at h2y ⊢
  have hyα0 : (0:ℝ) ≤ Yα := by linarith only [h2y, hy8]
  have hyαpos : (0:ℝ) < Yα := by linarith only [h2y, hy8]
  -- interval endpoints
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊Yα⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ Yα := Nat.floor_le hyα0
  have hyhi_gt : Yα - 1 < (yhi : ℝ) := by linarith [Nat.lt_floor_add_one Yα]
  -- least odd ≥ ylo (the AP start `a`, step 2)
  have hex : ∃ N, ylo ≤ N ∧ N % 2 = 1 := ⟨2 * ylo + 1, by omega, by omega⟩
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, haodd⟩ : ylo ≤ a ∧ a % 2 = 1 := Nat.find_spec hex
  have ha_lt : a < ylo + 2 := by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min hex (show a - 2 < a by omega) ⟨by omega, by omega⟩
  have haR : (a : ℝ) < y + 3 := by
    have h1 : (a : ℝ) < (ylo : ℝ) + 2 := by exact_mod_cast ha_lt
    linarith [hylo_lt]
  have hay : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  have haleyα : (a : ℝ) < Yα := by linarith only [haR, h2y, hy8]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  set count : ℕ := (yhi - a) / 2 + 1 with hcountdef
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 * i = a + 2 * j → i = j := by
    intro i _ j _ h; omega
  -- logWindow IS the odd AP `{a + 2·i : i < count}`
  have hFeq : logWindow y Yα = (Finset.range count).image (fun i => a + 2 * i) := by
    ext N
    simp only [Finset.mem_image, Finset.mem_range, logWindow, Finset.mem_filter,
      Nat.lt_add_one_iff]
    constructor
    · rintro ⟨_, hNodd, hNy, hNyα⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNodd⟩
      refine ⟨(N - a) / 2, ?_, ?_⟩
      · have : (N - a) / 2 ≤ (yhi - a) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      have hle_yhi : a + 2 * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / 2 := by omega
        have hmul : 2 * i ≤ yhi - a := by
          calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
            _ ≤ yhi - a := by omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : a + 2 * i ≤ ⌊Yα⌋₊ := hle_yhi
        have h2 : ⌊Yα⌋₊ ≤ ⌈Yα⌉₊ := Nat.floor_le_ceil _
        omega
      · omega
      · push_cast
        have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
        linarith [hay, h0]
      · have hle2 : (a + 2 * i : ℕ) ≤ yhi := hle_yhi
        have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcst]
  -- windowMass as the AP reciprocal sum
  have hWM : windowMass y Yα = ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    rw [windowMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
  -- lower-bound each term by `1/Yα` ⟹ `windowMass ≥ count/Yα`
  have hterm : ∀ i ∈ Finset.range count, Yα⁻¹ ≤ ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hile : a + 2 * i ≤ yhi := by
      have hile2 : i ≤ (yhi - a) / 2 := by omega
      have hmul : 2 * i ≤ yhi - a := by
        calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
          _ ≤ yhi - a := by omega
      omega
    have hposi : (0:ℝ) < (a : ℝ) + 2 * (i : ℝ) := by
      have ha0 : (0:ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
      linarith only [ha0, h0]
    have hle : (a : ℝ) + 2 * (i : ℝ) ≤ Yα := by
      have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hile
      push_cast at hcst; linarith [hyhi_le]
    exact inv_anti₀ hposi hle
  have hWMlb : (count : ℝ) * Yα⁻¹ ≤ windowMass y Yα := by
    rw [hWM]
    calc (count : ℝ) * Yα⁻¹
        = ∑ _i ∈ Finset.range count, Yα⁻¹ := by
          rw [Finset.sum_const, Finset.card_range]; ring_nf
      _ ≤ ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := Finset.sum_le_sum hterm
  -- count lower bound: `yhi + 1 ≤ a + 2·count`
  have hcountnat : yhi + 1 ≤ a + 2 * count := by omega
  have hac : (yhi : ℝ) + 1 ≤ (a : ℝ) + 2 * (count : ℝ) := by exact_mod_cast hcountnat
  have hcountR : Yα - y - 3 < 2 * (count : ℝ) := by linarith only [hac, hyhi_gt, haR]
  -- assemble: `windowMass ≥ count/Yα > (Yα-y-3)/(2Yα) ≥ 1/8`
  refine le_trans ?_ hWMlb
  rw [← div_eq_mul_inv, le_div_iff₀ hyαpos]
  linarith only [hcountR, h2y, hy8]

/-- ∃-form of `intTest_D_lower_atCX` (X-chase: `x₀ := X_windowBase`). -/
theorem intTest_D_lower_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (1/8 : ℝ) ≤ windowMass y (y ^ alpha) :=
  ⟨X_windowBase, intTest_D_lower_atCX⟩

/-- Original ∃-form of the window-normalizer lower bound: delegates to
`intTest_D_lower_atC` (big-C campaign, step 2: `D₀ := 1/8`, cutoff existential). -/
theorem intTest_D_lower :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      D₀ ≤ windowMass y (y ^ alpha) :=
  ⟨1/8, by norm_num, intTest_D_lower_atC⟩

/-- **Window normalizer two-sided estimate (5.19).**  `D = windowMass y (y^α) = ∑_{N∈[y,y^α] odd} 1/N`
equals the harmonic normaliser `(α−1)/2 · log y` up to an absolute additive `O(1)`.  This is the
denominator estimate the (5.19) single-value mass needs: `logUnifOdd(N*) = (1/N*)/D`.  The odd window
is the AP `{a + 2i : i < count}` with `a ≈ y`, `a + 2·count ≈ y^α`; the integral test
(`harmonic_ap_integral_bound` at step `M=2`) gives `D = (1/2)·log((a+2count)/a) + O(1/y)`, and the two
log endpoints match `(1/2)(log y^α − log y) = (α−1)/2·log y` up to `O(1/y)`. -/
theorem windowMass_estimate_atCX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      |windowMass y (y ^ alpha) - (alpha - 1) / 2 * Real.log y| ≤ 3 := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  have hx1 : (1:ℝ) ≤ x := by
    refine le_trans ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hxy : x ≤ y := by
    rcases hyset with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy8 : (8:ℝ) ≤ y := by
    refine le_trans ?_ (le_trans hx2000 hxy)
    have h1 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2] at h1; exact h1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by norm_num) hy8
  have hy1 : (1:ℝ) ≤ y := le_trans (by norm_num) hy8
  -- `log Yα = α · log y` computed BEFORE Yα is made opaque
  have hlogYα : Real.log (y ^ alpha) = alpha * Real.log y := Real.log_rpow hy0 alpha
  obtain ⟨Yα, hYα⟩ : ∃ Y : ℝ, y ^ alpha = Y := ⟨y ^ alpha, rfl⟩
  rw [hYα] at h2y hlogYα ⊢
  have hyα0 : (0:ℝ) ≤ Yα := by linarith only [h2y, hy8]
  have hyαpos : (0:ℝ) < Yα := by linarith only [h2y, hy8]
  -- interval endpoints (mirrors `intTest_D_lower`)
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊Yα⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ Yα := Nat.floor_le hyα0
  have hyhi_gt : Yα - 1 < (yhi : ℝ) := by linarith [Nat.lt_floor_add_one Yα]
  have hex : ∃ N, ylo ≤ N ∧ N % 2 = 1 := ⟨2 * ylo + 1, by omega, by omega⟩
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, haodd⟩ : ylo ≤ a ∧ a % 2 = 1 := Nat.find_spec hex
  have ha_lt : a < ylo + 2 := by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min hex (show a - 2 < a by omega) ⟨by omega, by omega⟩
  have haR : (a : ℝ) < y + 3 := by
    have h1 : (a : ℝ) < (ylo : ℝ) + 2 := by exact_mod_cast ha_lt
    linarith [hylo_lt]
  have hay : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  have haleyα : (a : ℝ) < Yα := by linarith only [haR, h2y, hy8]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  set count : ℕ := (yhi - a) / 2 + 1 with hcountdef
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 * i = a + 2 * j → i = j := by intro i _ j _ h; omega
  have hFeq : logWindow y Yα = (Finset.range count).image (fun i => a + 2 * i) := by
    ext N
    simp only [Finset.mem_image, Finset.mem_range, logWindow, Finset.mem_filter,
      Nat.lt_add_one_iff]
    constructor
    · rintro ⟨_, hNodd, hNy, hNyα⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNodd⟩
      refine ⟨(N - a) / 2, ?_, ?_⟩
      · have : (N - a) / 2 ≤ (yhi - a) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      have hle_yhi : a + 2 * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / 2 := by omega
        have hmul : 2 * i ≤ yhi - a := by
          calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
            _ ≤ yhi - a := by omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : a + 2 * i ≤ ⌊Yα⌋₊ := hle_yhi
        have h2 : ⌊Yα⌋₊ ≤ ⌈Yα⌉₊ := Nat.floor_le_ceil _
        omega
      · omega
      · push_cast
        have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
        linarith [hay, h0]
      · have hle2 : (a + 2 * i : ℕ) ≤ yhi := hle_yhi
        have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcst]
  have hWM : windowMass y Yα = ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    rw [windowMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
  -- positivity of `a` and endpoint reals
  have ha0 : (0:ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hane : (a : ℝ) ≠ 0 := ne_of_gt ha0
  have hYαne : Yα ≠ 0 := ne_of_gt hyαpos
  -- integral test at step 2
  have hharm := harmonic_ap_integral_bound ha0 (show (0:ℝ) < 2 by norm_num) count
  rw [← hWM] at hharm
  -- upper/lower nat bounds on `a + 2·count`
  have hac_lo : yhi + 1 ≤ a + 2 * count := by omega
  have hac_hi : a + 2 * count ≤ yhi + 2 := by omega
  have hacR_lo : (yhi : ℝ) + 1 ≤ (a : ℝ) + 2 * (count : ℝ) := by exact_mod_cast hac_lo
  have hacR_hi : (a : ℝ) + 2 * (count : ℝ) ≤ (yhi : ℝ) + 2 := by exact_mod_cast hac_hi
  -- `a + 2count` real positivity and > Yα
  have hAC0 : (0:ℝ) < (a : ℝ) + 2 * (count : ℝ) := by linarith only [ha0, hacR_lo, hyhi_gt]
  have hACgtY : Yα < (a : ℝ) + 2 * (count : ℝ) := by linarith only [hacR_lo, hyhi_gt]
  have hACleY2 : (a : ℝ) + 2 * (count : ℝ) ≤ Yα + 2 := by linarith only [hacR_hi, hyhi_le]
  -- the harmonic log argument, split
  set A2 := (a : ℝ) + 2 * (count : ℝ) with hA2
  -- P := log A2 − log Yα ∈ [0, 2/Yα]
  have hP_lo : Real.log Yα ≤ Real.log A2 := Real.log_le_log hyαpos (le_of_lt hACgtY)
  have hP_hi : Real.log A2 - Real.log Yα ≤ 2 / Yα := by
    rw [← Real.log_div (ne_of_gt hAC0) hYαne]
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    rw [div_sub_one hYαne, div_le_div_iff_of_pos_right hyαpos]
    linarith only [hACleY2]
  -- Q := log a − log y ∈ [0, 3/y]
  have hQ_lo : Real.log y ≤ Real.log a := Real.log_le_log hy0 hay
  have hQ_hi : Real.log (a : ℝ) - Real.log y ≤ 3 / y := by
    rw [← Real.log_div hane (ne_of_gt hy0)]
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    rw [div_sub_one (ne_of_gt hy0), div_le_div_iff_of_pos_right hy0]
    linarith only [haR]
  -- assemble via `harmonic` (|windowMass − (1/2)log(A2/a)| ≤ 1/a) + log_div + endpoint bounds
  rw [Real.log_div (ne_of_gt hAC0) hane] at hharm
  have h1a : (2:ℝ)⁻¹ ≤ 1 := by norm_num
  have hia : (a : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ ha0]; linarith only [hay, hy8]
  have h2Y : 2 / Yα ≤ 1 := by rw [div_le_one hyαpos]; linarith only [h2y, hy8]
  have h3y : 3 / y ≤ 1 := by rw [div_le_one hy0]; linarith only [hy8]
  -- target: rewrite `(α−1)/2·log y` via `hlogYα : log Yα = α·log y`
  have hT : (alpha - 1) / 2 * Real.log y = (2:ℝ)⁻¹ * (Real.log Yα - Real.log y) := by
    rw [hlogYα]; ring
  rw [abs_le] at hharm
  rw [hT, abs_le]
  obtain ⟨hh1, hh2⟩ := hharm
  constructor <;> nlinarith [hh1, hh2, hP_lo, hP_hi, hQ_lo, hQ_hi, hia, h2Y, h3y, hyαpos, hy0]

/-- ∃-form of `windowMass_estimate_atCX` (X-chase: `x₀ := X_windowBase`); the original
`windowMass_estimate` ∃C-form below delegates through here (step 2: `C := 3`). -/
theorem windowMass_estimate_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      |windowMass y (y ^ alpha) - (alpha - 1) / 2 * Real.log y| ≤ 3 :=
  ⟨X_windowBase, windowMass_estimate_atCX⟩

theorem windowMass_estimate :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      |windowMass y (y ^ alpha) - (alpha - 1) / 2 * Real.log y| ≤ C := by
  obtain ⟨x₀, h⟩ := windowMass_estimate_atC
  exact ⟨3, x₀, by norm_num, h⟩

/-- **Window nonemptiness** — for large `x` there is an odd integer in `[y, y^α]` (the interval has
length `y^α − y → ∞`).  Owed: an explicit odd point, e.g. `2⌊y/2⌋+1`.  Cutoff-pinned ∀-form
(X-chase). -/
theorem logWindow_nonempty_atX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (logWindow y (y ^ alpha)).Nonempty := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hnz : 0 < nZero x := hzpos x hxz
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  have hM2 : (2:ℝ) ≤ ((2 ^ (3 * nZero x) : ℕ) : ℝ) := by
    have hnat : (2:ℕ) ≤ 2 ^ (3 * nZero x) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (3 * nZero x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have hy2 : (2:ℝ) ≤ y := le_trans hM2 hMy
  have hy0 : (0:ℝ) < y := by linarith
  have hgap : y + 2 ≤ y ^ alpha := by nlinarith [h2y, hy2]
  -- witness: least odd ≥ ⌈y⌉₊
  set k : ℕ := ⌈y⌉₊ with hkdef
  have hk_ge : y ≤ (k : ℝ) := Nat.le_ceil y
  have hk_lt : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  set N : ℕ := k + (k + 1) % 2 with hNdef
  have hN_odd : N % 2 = 1 := by omega
  have hN_ge : k ≤ N := by omega
  have hN_le : N ≤ k + 1 := by omega
  have hNy : y ≤ (N : ℝ) := le_trans hk_ge (by exact_mod_cast hN_ge)
  have hNyα : (N : ℝ) ≤ y ^ alpha := by
    have : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hN_le
    linarith [hk_lt, hgap]
  refine ⟨N, ?_⟩
  simp only [logWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]
  refine ⟨?_, hN_odd, hNy, hNyα⟩
  have h1 : N ≤ ⌊y ^ alpha⌋₊ := Nat.le_floor hNyα
  have h2 : ⌊y ^ alpha⌋₊ ≤ ⌈y ^ alpha⌉₊ := Nat.floor_le_ceil _
  omega

/-- ∃-form of `logWindow_nonempty_atX` (X-chase: `x₀ := X_windowBase`). -/
theorem logWindow_nonempty_of_large :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (logWindow y (y ^ alpha)).Nonempty :=
  ⟨X_windowBase, logWindow_nonempty_atX⟩

/-- The integral-test dTV constant: `c/D₀` at `c = 2` (`intTest_class_dev_atC`),
`D₀ = 1/8` (`intTest_D_lower_atC`) — big-C campaign, step 2. -/
noncomputable def K_intTest : ℝ := 2 / (1 / 8)

theorem K_intTest_pos : 0 < K_intTest := by unfold K_intTest; norm_num

/-- The `intTest_error` cutoff (X-chase): the witness max-tree over the four inputs. -/
noncomputable def X_intTestErr : ℝ :=
  max (max X_intTestDev X_windowBase) (max X_windowBase (max X_nZeroPos 1))

theorem intTest_error_atCX :
    ∀ x : ℝ, X_intTestErr ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K_intTest * ((2 : ℝ) ^ (3 * (nZero x : ℝ)) / y) := by
  have hdev := intTest_class_dev_atCX
  have hDl := intTest_D_lower_atCX
  have hnon := logWindow_nonempty_atX
  have hzpos := nZero_pos_atX
  set x₀d : ℝ := X_intTestDev with hx₀ddef
  set x₀D : ℝ := X_windowBase with hx₀Ddef
  set x₀n : ℝ := X_windowBase with hx₀ndef
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show K_intTest = 2 / (1/8 : ℝ) from rfl,
    show X_intTestErr = max (max x₀d x₀D) (max x₀n (max x₀z 1)) from rfl]
  intro x hx y hy
  have hxd : x₀d ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxD : x₀D ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxn : x₀n ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxz : x₀z ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hx)
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hx)
  -- `y ≥ 1`, `y^α ≥ 1`, `y > 0`
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  -- the pieces
  have hn'pos : 0 < 3 * nZero x := by have := hzpos x hxz; omega
  have hDpos : 0 < windowMass y (y ^ alpha) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (hDl x hxD y hy)
  obtain ⟨t, ht⟩ := hdev x hxd y hy
  have hbound := intTest_dTV_le hyα1 (hnon x hxn y hy) hn'pos hDpos ht
  refine le_trans hbound ?_
  -- `2·(c/y)·2^{n'-1}/D ≤ (c/D₀)·(2^{3n₀}/y)`
  set n' := 3 * nZero x with hn'def
  set B : ℝ := ((2 ^ (n' - 1) : ℕ) : ℝ) with hBdef
  have hBpos : 0 < B := by rw [hBdef]; positivity
  have hpow : (2 : ℝ) ^ (3 * (nZero x : ℝ)) = 2 * B := by
    rw [hBdef, show (3 : ℝ) * (nZero x : ℝ) = ((n' : ℕ) : ℝ) by rw [hn'def]; push_cast; ring,
      Real.rpow_natCast]
    rw [show n' = (n' - 1) + 1 by omega, pow_succ]
    push_cast; ring
  rw [hpow]
  have hDge : (1/8 : ℝ) ≤ windowMass y (y ^ alpha) := hDl x hxD y hy
  rw [show 2 * (2 / y) * B / windowMass y (y ^ alpha)
        = 2 * 2 * B / (y * windowMass y (y ^ alpha)) by field_simp,
      show 2 / (1/8 : ℝ) * (2 * B / y) = 2 * 2 * B / (y * (1/8)) by field_simp]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hDge hypos.le

/-- ∃-form of `intTest_error_atCX` (X-chase: `x₀ := X_intTestErr`). -/
theorem intTest_error_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K_intTest * ((2 : ℝ) ^ (3 * (nZero x : ℝ)) / y) :=
  ⟨X_intTestErr, intTest_error_atCX⟩

/-- Original ∃-form of the integral-test error estimate: delegates to `intTest_error_atC`
(big-C campaign, step 2: `K := K_intTest`). -/
theorem intTest_error :
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K * ((2 : ℝ) ^ (3 * (nZero x : ℝ)) / y) :=
  ⟨K_intTest, K_intTest_pos, intTest_error_atC⟩

/-- **The integral test** (Tao pp.20, the one new analytic brick of C7).  For the log-uniform window
`N_y` on odds in `[y, y^α]`, its reduction mod `2^{3 n₀}` is within `≪ 2^{-3 n₀}` (total variation)
of the uniform law on odd residues.  This is precisely the hypothesis consumed by `valuation_dist`
(Prop 1.9) and `valuation_tail` (Lemma 4.1); they do NOT prove it.  Owed.

Proof idea (owed): the count of odd `N ∈ [y,y^α]` in a fixed residue class mod `2^{3n₀}` is
`(1 + O(2^{3n₀}/y))` times the average, by comparing `∑_{N ≡ r} 1/N` to `∫ dt/t` over the window
(the "integral test" / summation-by-parts); with `2^{3n₀} ≍ x^{0.3} ≪ y ≍ x`, the error is `≪ 2^{-3n₀}`.

The `integral_test_logUnif` cutoff (X-chase). -/
noncomputable def X_intTestLogUnif : ℝ := max X_intTestErr 1

theorem integral_test_logUnif_atCX :
    ∀ x : ℝ, X_intTestLogUnif ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K_intTest * (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) := by
  -- Assembled from the analytic error estimate `intTest_error` (dTV ≤ K·2^{3n₀}/y) and the numeric
  -- closure `intTest_numeric` (2^{3n₀}/y ≤ 2^{-3n₀}).  Only `intTest_error` carries owed content.
  have herr := intTest_error_atCX
  have hnum := intTest_numeric_atX
  set x₀e : ℝ := X_intTestErr with hx₀edef
  set x₀n : ℝ := (1 : ℝ) with hx₀ndef
  rw [show X_intTestLogUnif = max x₀e x₀n from rfl]
  intro x hx y hy
  have hxe : x₀e ≤ x := le_trans (le_max_left _ _) hx
  have hxn : x₀n ≤ x := le_trans (le_max_right _ _) hx
  exact le_trans (herr x hxe y hy)
    (mul_le_mul_of_nonneg_left (hnum x hxn y hy) K_intTest_pos.le)

/-- ∃-form of `integral_test_logUnif_atCX` (X-chase: `x₀ := X_intTestLogUnif`). -/
theorem integral_test_logUnif_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K_intTest * (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) :=
  ⟨X_intTestLogUnif, integral_test_logUnif_atCX⟩

/-- Original ∃-form of the integral test: delegates to `integral_test_logUnif_atC`
(big-C campaign, step 2: `K := K_intTest`). -/
theorem integral_test_logUnif :
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K * (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) :=
  ⟨K_intTest, K_intTest_pos, integral_test_logUnif_atC⟩

/-- **Lower-tail (underflow) analogue of `geomHalf_overflow_le_Gweight`.**  For the iid `Geom(2)`
vector, the mass on `{∑ ≤ 2n − λ}` is `≤ C·G_{1+n}(c·λ)`, because `∑ ≤ 2n − λ ⟹ |∑ − 2n| ≥ λ`.
This is what turns the two-sided `geomHalf_tail_bound` into a bound on the LOWER tail of the
valuation sum. -/
theorem geomHalf_underflow_le_Gweight (c C : ℝ)
    (htail : ∀ (n : Nat) (lam : ℝ), 0 ≤ lam →
      (∑' L : Nat, if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0) ≤
        C * Gweight (1 + n) (c * lam))
    (n : Nat) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∑' a : Fin n → Nat, if (pre a n : ℝ) ≤ 2 * n - lam then ((geomHalf.iid n) a).toReal else 0) ≤
      C * Gweight (1 + n) (c * lam) := by
  have hbridge :
      (∑' a : Fin n → Nat, if (pre a n : ℝ) ≤ 2 * n - lam then ((geomHalf.iid n) a).toReal else 0)
        = (∑' L : Nat, if (L : ℝ) ≤ 2 * n - lam then ((iidSum geomHalf n) L).toReal else 0) := by
    let E : Set Nat := {L | (L : ℝ) ≤ 2 * n - lam}
    have hmap := PMF.expect_map_of_nonneg (geomHalf.iid n) (fun a => ∑ i, a i)
      (Set.indicator E 1) (fun L => Set.indicator_nonneg (fun _ _ => zero_le_one) L)
    rw [show (geomHalf.iid n).map (fun a => ∑ i, a i) = iidSum geomHalf n from rfl] at hmap
    unfold PMF.expect at hmap
    simpa only [Function.comp_apply, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply,
      mul_ite, mul_one, mul_zero, pre_eq_fin_sum] using hmap.symm
  rw [hbridge]
  have hdom : ∀ L : Nat,
      (if (L : ℝ) ≤ 2 * n - lam then ((iidSum geomHalf n) L).toReal else 0) ≤
        if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0 := by
    intro L
    by_cases hL : (L : ℝ) ≤ 2 * n - lam
    · have hdev : lam ≤ |(L : ℝ) - 2 * n| := le_abs.mpr (Or.inr (by linarith))
      rw [ite_eq_left hL, ite_eq_left hdev]
    · rw [ite_eq_right hL]; positivity
  have hsum : Summable fun L : Nat =>
      if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0 :=
    Summable.of_nonneg_of_le (fun L => by split <;> positivity)
      (fun L => by split <;> simp [ENNReal.toReal_nonneg])
      (ENNReal.summable_toReal (iidSum geomHalf n).tsum_coe_ne_top)
  exact le_trans ((Summable.of_nonneg_of_le (fun L => by split <;> positivity) hdom hsum).tsum_le_tsum
    hdom hsum) (htail n lam hlam)

/-- The `two_rpow_neg_nZero_le` cutoff (X-chase) — independent of the exponent slack `c`. -/
noncomputable def X_rpowNZero : ℝ := (2 : ℝ) ^ (20 : ℕ)

theorem two_rpow_neg_nZero_le_atX {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, X_rpowNZero ≤ x →
      (2 : ℝ) ^ (-c * (nZero x : ℝ)) ≤ x ^ (-(c / 20)) := by
  rw [show X_rpowNZero = (2 : ℝ) ^ (20 : ℕ) from rfl]
  intro x hx
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have hxlog : (20 : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at h
  have hfloor : Real.log x / (10 * Real.log 2) < (nZero x : ℝ) + 1 := by
    unfold nZero; exact Nat.lt_floor_add_one _
  have hν : Real.log x - 10 * Real.log 2 < (nZero x : ℝ) * (10 * Real.log 2) := by
    rw [div_lt_iff₀ (by positivity)] at hfloor; nlinarith [hfloor]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith [hν, hxlog, hc, hlog2, mul_pos hc hlog2]

/-- **(5.1) conversion** with the cutoff existential: ∃-form of `two_rpow_neg_nZero_le_atX`
(X-chase: `x₀ := X_rpowNZero`). -/
theorem two_rpow_neg_nZero_le_explicit {c : ℝ} (hc : 0 < c) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (2 : ℝ) ^ (-c * (nZero x : ℝ)) ≤ x ^ (-(c / 20)) :=
  ⟨X_rpowNZero, two_rpow_neg_nZero_le_atX hc⟩

/-- **(5.1) conversion**: geometric decay `2^{-c·n₀}` (with `n₀ = nZero x ≍ log x/(10 log 2)`) is
`≤ x^{-c/20}` for `x ≥ 2^20`.  Turns a `2^{-c n₀}` bound into an `x^{-c'}` bound. -/
theorem two_rpow_neg_nZero_le {c : ℝ} (hc : 0 < c) :
    ∃ c' x₀ : ℝ, 0 < c' ∧ ∀ x : ℝ, x₀ ≤ x →
      (2 : ℝ) ^ (-c * (nZero x : ℝ)) ≤ x ^ (-c') := by
  obtain ⟨x₀, h⟩ := two_rpow_neg_nZero_le_explicit hc
  exact ⟨c / 20, x₀, by positivity, h⟩

/-- The `c`-witness of `valSum_lower_geom` (effective-constants campaign):
`min cd cg` with `cd = c_valuationDist 1` and `cg = finalDecay (c_geomTail · 0.1) / log 2`.
Numerically `cd = 1/(320000·log 2)`, `cg = 1/(32000000·log 2)`, so the min is `cg`. -/
noncomputable def c_valSumGeom : ℝ :=
  min (c_valuationDist 1) (finalDecay (c_geomTail * 0.1) / Real.log 2)

theorem c_valSumGeom_pos : 0 < c_valSumGeom :=
  lt_min (c_valuationDist_pos one_pos)
    (div_pos (finalDecay_pos (mul_pos c_geomTail_pos (by norm_num)))
      (Real.log_pos one_lt_two))

/-- The (5.5) geometric-tail constant: `Cd + 2·Ct` at `Cd = C_valuationDistC K_intTest`,
`Ct = C_geomTail` (big-C campaign, step 2). -/
noncomputable def C_valSumGeom : ℝ := C_valuationDistC K_intTest + 2 * C_geomTail

theorem C_valSumGeom_pos : 0 < C_valSumGeom := by
  unfold C_valSumGeom
  nlinarith [C_valuationDistC_pos K_intTest_pos, C_geomTail_pos]

/-- The `valSum_lower_geom` cutoff (X-chase). -/
noncomputable def X_valSumGeom : ℝ := max X_intTestLogUnif 1

theorem valSum_lower_geom_atCX :
    ∀ x : ℝ, X_valSumGeom ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * (2 : ℝ) ^ (-c_valSumGeom * (nZero x : ℝ)) := by
  have herr := integral_test_logUnif_atCX
  set x₀e : ℝ := X_intTestLogUnif with hx₀edef
  have hdist := valuation_dist_atC 1 K_intTest (by norm_num) K_intTest_pos
  have htail := geomHalf_tail_bound_atC
  set Cd : ℝ := C_valuationDistC K_intTest with hCddef
  have hCd : 0 < Cd := C_valuationDistC_pos K_intTest_pos
  set K : ℝ := K_intTest with hKdef
  have hK : 0 < K := K_intTest_pos
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  set cd : ℝ := c_valuationDist 1 with hcddef
  have hcd : 0 < cd := c_valuationDist_pos one_pos
  set d : ℝ := c_geomTail * 0.1 with hddef
  have hd : 0 < d := mul_pos c_geomTail_pos (by norm_num)
  set cg : ℝ := finalDecay d / Real.log 2 with hcgdef
  have hcg : 0 < cg := div_pos (finalDecay_pos hd) (Real.log_pos one_lt_two)
  set c : ℝ := min cd cg with hcdef
  have hc : 0 < c := lt_min hcd hcg
  have hceq : c_valSumGeom = c := rfl
  rw [hceq, show C_valSumGeom = Cd + 2 * Ct from rfl,
    show X_valSumGeom = max x₀e 1 from rfl]
  intro x hx y hy
  have hxe : x₀e ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  have hodd : ∀ N ∈ (logUnifOdd y (y ^ alpha)).support, N % 2 = 1 :=
    fun N hN => (logUnifOdd_support_le hyα1 hN).1
  have hsize : (2 + 1) * (nZero x : ℝ) ≤ ((3 * nZero x : ℕ) : ℝ) :=
    le_of_eq (by push_cast; ring)
  have hmod : PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
      (unifOddMod (3 * nZero x)) ≤ K * (2 : ℝ) ^ (-((3 * nZero x : ℕ) : ℝ)) := by
    rw [show ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) by push_cast; ring]
    exact herr x hxe y hy
  have hdistPQ := hdist (nZero x) (3 * nZero x) (logUnifOdd y (y ^ alpha)) hsize hodd hmod
  set P : PMF (Fin (nZero x) → ℕ) := (logUnifOdd y (y ^ alpha)).map fun N => valVec N (nZero x)
    with hPdef
  set Q : PMF (Fin (nZero x) → ℕ) := geomHalf.iid (nZero x) with hQdef
  set E : Set (Fin (nZero x) → ℕ) := {a | (pre a (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} with hEdef
  have htarget : (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
      = P.expect (Set.indicator E 1) := by
    rw [hPdef, PMF.expect_map_of_nonneg (logUnifOdd y (y ^ alpha)) (fun N => valVec N (nZero x))
      (Set.indicator E 1) (fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) a)]
    unfold PMF.expect
    apply tsum_congr; intro N
    congr 1
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq, hEdef,
      pre_valVec (le_refl (nZero x)), Pi.one_apply]
  have hQside : Q.expect (Set.indicator E 1)
      ≤ Ct * Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ))) := by
    have key := geomHalf_underflow_le_Gweight c_geomTail Ct htail (nZero x)
      (0.1 * (nZero x : ℝ)) (by positivity)
    rw [show (2 : ℝ) * (nZero x : ℝ) - 0.1 * (nZero x : ℝ) = 1.9 * (nZero x : ℝ) from by ring] at key
    refine le_trans (le_of_eq ?_) key
    rw [hQdef, hEdef]
    unfold PMF.expect
    apply tsum_congr; intro a
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hevent := PMF.abs_expect_indicator_sub_le_dTV P Q E
  have hXevent : P.expect (Set.indicator E 1) ≤ Q.expect (Set.indicator E 1) + P.dTV Q := by
    have := le_abs_self (P.expect (Set.indicator E 1) - Q.expect (Set.indicator E 1))
    linarith [hevent, this]
  have hGdecay : Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ)))
      ≤ 2 * (2 : ℝ) ^ (-cg * (nZero x : ℝ)) := by
    rw [show c_geomTail * (0.1 * (nZero x : ℝ)) = d * (nZero x : ℝ) from by rw [hddef]; ring]
    refine le_trans (Gweight_linear_le d hd (nZero x)) ?_
    rw [hcgdef]
    have hexp := exp_linearDecay_le_two_rpow d (nZero x)
    linarith [hexp]
  have hcgmono : (2 : ℝ) ^ (-cg * (nZero x : ℝ)) ≤ (2 : ℝ) ^ (-c * (nZero x : ℝ)) :=
    two_rpow_decay_mono (min_le_right cd cg) (nZero x)
  have hcdmono : (2 : ℝ) ^ (-cd * (nZero x : ℝ)) ≤ (2 : ℝ) ^ (-c * (nZero x : ℝ)) :=
    two_rpow_decay_mono (min_le_left cd cg) (nZero x)
  rw [htarget]
  calc P.expect (Set.indicator E 1)
      ≤ Q.expect (Set.indicator E 1) + P.dTV Q := hXevent
    _ ≤ Ct * Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ)))
          + Cd * (2 : ℝ) ^ (-cd * (nZero x : ℝ)) := add_le_add hQside hdistPQ
    _ ≤ Ct * (2 * (2 : ℝ) ^ (-cg * (nZero x : ℝ))) + Cd * (2 : ℝ) ^ (-cd * (nZero x : ℝ)) := by
        gcongr
    _ ≤ Ct * (2 * (2 : ℝ) ^ (-c * (nZero x : ℝ))) + Cd * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by
        gcongr
    _ = (Cd + 2 * Ct) * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by ring

/-- ∃-form of `valSum_lower_geom_atCX` (X-chase: `x₀ := X_valSumGeom`). -/
theorem valSum_lower_geom_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * (2 : ℝ) ^ (-c_valSumGeom * (nZero x : ℝ)) :=
  ⟨X_valSumGeom, valSum_lower_geom_atCX⟩

/-- Original explicit-`c` form: delegates to `valSum_lower_geom_atC` (big-C campaign,
step 2: `C := C_valSumGeom`). -/
theorem valSum_lower_geom_explicit :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C * (2 : ℝ) ^ (-c_valSumGeom * (nZero x : ℝ)) := by
  obtain ⟨x₀, h⟩ := valSum_lower_geom_atC
  exact ⟨C_valSumGeom, x₀, C_valSumGeom_pos, h⟩

/-- **Paper (5.5)** in `2^{-c n₀}` form — the probabilistic lower tail.  Feed `integral_test_logUnif`
into `valuation_dist` (5.4), then bound `ℙ(∑ valVec ≤ 1.9 n₀) = ℙ(deviation ≥ 0.1 n₀)` on the
`Geom(2)^{n₀}` side by `geomHalf_underflow_le_Gweight`, and control the difference by the dTV. -/
theorem valSum_lower_geom :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by
  obtain ⟨C, x₀, hC, h⟩ := valSum_lower_geom_explicit
  exact ⟨c_valSumGeom, C, x₀, c_valSumGeom_pos, hC, h⟩

/-- The `c`-witness of `valSum_lower_tail` / `first_passage_nonescape` — and, by the step-1
branch trace (PENDING_WORK.md 2026-07-16), of the whole `c`-tower: `c_valSumGeom / 20`,
numerically `1 / (640000000 · log 2)`. -/
noncomputable def c_valSumTail : ℝ := c_valSumGeom / 20

theorem c_valSumTail_pos : 0 < c_valSumTail :=
  div_pos c_valSumGeom_pos (by norm_num)

/-- The `valSum_lower_tail` cutoff (X-chase). -/
noncomputable def X_valSumTail : ℝ := max X_valSumGeom X_rpowNZero

theorem valSum_lower_tail_atCX :
    ∀ x : ℝ, X_valSumTail ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) := by
  have hgeom := valSum_lower_geom_atCX
  have hconv := two_rpow_neg_nZero_le_atX c_valSumGeom_pos
  set x₀g : ℝ := X_valSumGeom with hx₀gdef
  set x₀c : ℝ := X_rpowNZero with hx₀cdef
  rw [show X_valSumTail = max x₀g x₀c from rfl]
  intro x hx y hy
  have hxg : x₀g ≤ x := le_trans (le_max_left _ _) hx
  have hxc : x₀c ≤ x := le_trans (le_max_right _ _) hx
  exact le_trans (hgeom x hxg y hy)
    (mul_le_mul_of_nonneg_left (hconv x hxc) C_valSumGeom_pos.le)

/-- ∃-form of `valSum_lower_tail_atCX` (X-chase: `x₀ := X_valSumTail`). -/
theorem valSum_lower_tail_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) :=
  ⟨X_valSumTail, valSum_lower_tail_atCX⟩

/-- `valSum_lower_tail` with the `c`-slot pinned to `c_valSumTail`; `C` and the threshold
stay existential. Sibling of the ratified `valSum_lower_tail`, which delegates here.
Now delegates to `valSum_lower_tail_atC` (big-C campaign, step 2: `C := C_valSumGeom`). -/
theorem valSum_lower_tail_explicit :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C * x ^ (-c_valSumTail) := by
  obtain ⟨x₀, h⟩ := valSum_lower_tail_atC
  exact ⟨C_valSumGeom, x₀, C_valSumGeom_pos, h⟩

/-- **Paper (5.5)** — the lower-tail bound: the total valuation `|ā^{(n₀)}(N_y)| = valSum N_y n₀`
falls at or below `1.9 n₀` with probability `≪ x^{-c}`.  Assembled from `valSum_lower_geom`
(the probabilistic `2^{-c n₀}` bound) and `two_rpow_neg_nZero_le` (the `n₀ ≍ log x` conversion). -/
theorem valSum_lower_tail :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C * x ^ (-c) := by
  obtain ⟨C, x₀, hC, h⟩ := valSum_lower_tail_explicit
  exact ⟨c_valSumTail, C, x₀, c_valSumTail_pos, hC, h⟩

/-- The `rpow_le_eps_mul_of_lt_one` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_rpowEps (θ ε : ℝ) : ℝ := max 1 ((1 / ε) ^ (1 / (1 - θ)))

/-- Universal-cutoff form of `rpow_le_eps_mul_of_lt_one` (X-chase). -/
theorem rpow_le_eps_mul_of_lt_one_atX {θ ε : ℝ} (hθ1 : θ < 1) (hε : 0 < ε) :
    1 ≤ X_rpowEps θ ε ∧ ∀ x : ℝ, X_rpowEps θ ε ≤ x → x ^ θ ≤ ε * x := by
  rw [show X_rpowEps θ ε = max 1 ((1 / ε) ^ (1 / (1 - θ))) from rfl]
  refine ⟨le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hlb : (1 / ε) ^ (1 / (1 - θ)) ≤ x := le_trans (le_max_right _ _) hx
  have hkey : 1 / ε ≤ x ^ (1 - θ) := by
    have hmono := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlb (le_of_lt h1θ)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt h1θ), Real.rpow_one] at hmono
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hsplit : x ^ θ * x ^ (1 - θ) = x := by
    rw [← Real.rpow_add hxpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have h1 : 1 ≤ ε * x ^ (1 - θ) := by
    have hmul := mul_le_mul_of_nonneg_left hkey hε.le
    rwa [mul_one_div, div_self (ne_of_gt hε)] at hmul
  calc x ^ θ = x ^ θ * 1 := (mul_one _).symm
    _ ≤ x ^ θ * (ε * x ^ (1 - θ)) := mul_le_mul_of_nonneg_left h1 hxθ.le
    _ = ε * (x ^ θ * x ^ (1 - θ)) := by ring
    _ = ε * x := by rw [hsplit]

/-- **Sub-linear powers are eventually dominated.**  For `0 ≤ θ < 1` and `ε > 0`, `x^θ ≤ ε·x` for
all large `x`.  (Take `x₀ = max 1 ((1/ε)^{1/(1-θ)}`).)  The workhorse for the `O(x^{0.99}) ≤ x`
closing of the descent.  Delegates to `rpow_le_eps_mul_of_lt_one_atX` (X-chase). -/
theorem rpow_le_eps_mul_of_lt_one {θ ε : ℝ} (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → x ^ θ ≤ ε * x :=
  ⟨X_rpowEps θ ε, (rpow_le_eps_mul_of_lt_one_atX hθ1 hε).1,
    (rpow_le_eps_mul_of_lt_one_atX hθ1 hε).2⟩

/-- The `descent_pow_bounds` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_descentPow : ℝ := (2 : ℝ) ^ (30 : ℕ)

/-- Universal-cutoff form of `descent_pow_bounds` (X-chase). -/
theorem descent_pow_bounds_atX :
    1 ≤ X_descentPow ∧ ∀ x : ℝ, X_descentPow ≤ x →
      (3 : ℝ) ^ (nZero x) ≤ x ^ (0.2 : ℝ) ∧
      (3 : ℝ) ^ (nZero x) * x ^ (alpha ^ 3) / (2 : ℝ) ^ (1.9 * (nZero x : ℝ)) ≤ x ^ (0.99 : ℝ) := by
  rw [show X_descentPow = (2 : ℝ) ^ (30 : ℕ) from rfl]
  refine ⟨by norm_num, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hxpos : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < (3 : ℝ) ^ (5 : ℕ) by positivity)
      (show (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hlog30 : (30 : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [show (30 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (30 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by positivity) hx
  have harg : 0 ≤ Real.log x / (10 * Real.log 2) := by positivity
  have hν_le' : (nZero x : ℝ) * (10 * Real.log 2) ≤ Real.log x := by
    have h : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le harg
    exact (le_div_iff₀ (by positivity)).mp h
  have hν_ge' : Real.log x < ((nZero x : ℝ) + 1) * (10 * Real.log 2) := by
    have h : Real.log x / (10 * Real.log 2) < (nZero x : ℝ) + 1 := by
      unfold nZero; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ (by positivity)).mp h
  have hν0 : (0 : ℝ) ≤ (nZero x : ℝ) := Nat.cast_nonneg _
  have hprod2 : (0 : ℝ) ≤ (nZero x : ℝ) * (8 * Real.log 2 - 5 * Real.log 3) :=
    mul_nonneg hν0 (by linarith)
  refine ⟨?_, ?_⟩
  · -- 3^{n₀} ≤ x^{0.2}
    rw [← Real.rpow_natCast (3 : ℝ) (nZero x),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    nlinarith [hν_le', hprod2, hlog2, hL0]
  · -- 3^{n₀}·x^{α³}/2^{1.9 n₀} ≤ x^{0.99}
    have hα3 : alpha ^ 3 ≤ 1.01 := by unfold alpha; norm_num
    rw [← Real.rpow_natCast (3 : ℝ) (nZero x),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos hxpos (alpha ^ 3),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hxpos (0.99 : ℝ),
        ← Real.exp_add, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [hν_le', hν_ge', hprod2, hlog2, hL0, hlog30, hα3, hν0]

/-- **The two power bounds of the descent numeric** (`2^{n₀} ≍ x^{0.1}`, `n₀ = ⌊log x/(10 log 2)⌋`).
For large `x`: `3^{n₀} ≤ x^{0.2}` and `3^{n₀}·x^{α³}/2^{1.9 n₀} ≤ x^{0.99}`.  The only transcendental
input is `log 3 / log 2 ≤ 8/5`, which is the clean rational fact `3^5 = 243 ≤ 256 = 2^8`.
Delegates to `descent_pow_bounds_atX` (X-chase). -/
theorem descent_pow_bounds :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (3 : ℝ) ^ (nZero x) ≤ x ^ (0.2 : ℝ) ∧
      (3 : ℝ) ^ (nZero x) * x ^ (alpha ^ 3) / (2 : ℝ) ^ (1.9 * (nZero x : ℝ)) ≤ x ^ (0.99 : ℝ) :=
  ⟨X_descentPow, descent_pow_bounds_atX.1, descent_pow_bounds_atX.2⟩

/-- The `descent_passes` cutoff (X-chase): the witness max-tree copied verbatim from its
proof, with the obtained locals replaced by their explicit `X_*` names. -/
noncomputable def X_descentPasses : ℝ :=
  max (max (X_rpowEps (0.99 : ℝ) (1 / 4 : ℝ)) (X_rpowEps (0.2 : ℝ) (1 / 4 : ℝ)))
    (max X_descentPow 2)

/-- **The descent step** (Tao pp.21, over (1.5)/(1.7)).  For `x` large and `N` in the support of the
log-uniform window (`N` odd, `y ≤ N ≤ y^α ≤ x^{α³}`), if the total valuation `valSum N n₀` exceeds
`1.9 n₀`, then `Syr^{n₀}(N) ≤ 3^{n₀} 2^{-1.9 n₀} x^{α³} + O(3^{n₀}) = O(x^{0.99}) ≤ x`, so `N` passes.
Uses `syr_descent_bound` (C2 core) + `descent_pow_bounds` (numeric) + `rpow_le_eps_mul_of_lt_one`.
Universal-cutoff form (X-chase). -/
theorem descent_passes_atX :
    ∀ x : ℝ, X_descentPasses ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ N ∈ (logUnifOdd y (y ^ alpha)).support,
        1.9 * (nZero x : ℝ) < (valSum N (nZero x) : ℝ) → passes ⌊x⌋₊ N := by
  obtain ⟨hxa1, hxa⟩ := rpow_le_eps_mul_of_lt_one_atX (θ := (0.99 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨hxb1, hxb⟩ := rpow_le_eps_mul_of_lt_one_atX (θ := (0.2 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨hxc1, hpow⟩ := descent_pow_bounds_atX
  set xa : ℝ := X_rpowEps (0.99 : ℝ) (1 / 4 : ℝ) with hxadef
  set xb : ℝ := X_rpowEps (0.2 : ℝ) (1 / 4 : ℝ) with hxbdef
  set xc : ℝ := X_descentPow with hxcdef
  rw [show X_descentPasses = max (max xa xb) (max xc 2) from rfl]
  refine fun x hx y hy N hNsupp hval => ?_
  have hxa' : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb' : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc' : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hone : ∀ z : ℝ, 0 ≤ z → (1 : ℝ) ≤ x ^ z := fun z hz => by
    calc (1 : ℝ) = 1 ^ z := (Real.one_rpow z).symm
      _ ≤ x ^ z := Real.rpow_le_rpow zero_le_one hx1 hz
  have haα : (0 : ℝ) ≤ alpha := by unfold alpha; norm_num
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h]
    · exact hone alpha haα
    · exact hone (alpha ^ 2) (by positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    calc (1 : ℝ) = 1 ^ alpha := (Real.one_rpow alpha).symm
      _ ≤ y ^ alpha := Real.rpow_le_rpow zero_le_one hyge1 haα
  obtain ⟨hodd, hNle⟩ := logUnifOdd_support_le hyα1 hNsupp
  have hNb : (N : ℝ) ≤ x ^ (alpha ^ 3) := by
    refine le_trans hNle ?_
    rcases hy with h | h
    · rw [h, ← Real.rpow_mul hxpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; nlinarith)
    · rw [h, ← Real.rpow_mul hxpos.le]
      exact le_of_eq (by rw [show alpha ^ 2 * alpha = alpha ^ 3 by ring])
  -- descent bound cast to ℝ
  have h2v : (0 : ℝ) < 2 ^ (valSum N (nZero x)) := by positivity
  have hsdR : (2 : ℝ) ^ (valSum N (nZero x)) * (syr^[nZero x] N : ℝ)
      ≤ 3 ^ (nZero x) * (N : ℝ) + 2 ^ (valSum N (nZero x)) * 3 ^ (nZero x) := by
    exact_mod_cast syr_descent_bound N (nZero x) hodd
  have hsyr_le : (syr^[nZero x] N : ℝ)
      ≤ 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x) := by
    have hrhs : (3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x))
          * 2 ^ (valSum N (nZero x))
        = 3 ^ (nZero x) * (N : ℝ) + 3 ^ (nZero x) * 2 ^ (valSum N (nZero x)) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ h2v
    rw [hrhs]; nlinarith [hsdR]
  have h2vge : (2 : ℝ) ^ (1.9 * (nZero x : ℝ)) ≤ 2 ^ (valSum N (nZero x)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (valSum N (nZero x))]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hval)
  have hfrac : 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x))
      ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) := by
    have hnumpos : (0 : ℝ) ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) := by positivity
    calc 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x))
        ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (valSum N (nZero x)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNb (by positivity)) h2v.le
      _ ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) :=
          div_le_div_of_nonneg_left hnumpos (by positivity) h2vge
  obtain ⟨hp1, hp2⟩ := hpow x hxc'
  have hsyr_final : (syr^[nZero x] N : ℝ) ≤ x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) := by
    calc (syr^[nZero x] N : ℝ)
        ≤ 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x) := hsyr_le
      _ ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) + 3 ^ (nZero x) :=
          add_le_add hfrac (le_refl _)
      _ ≤ x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) := add_le_add hp2 hp1
  have hxx : x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) ≤ x - 1 := by
    have ha := hxa x hxa'
    have hb := hxb x hxb'
    nlinarith [ha, hb, hx2]
  refine ⟨nZero x, ?_⟩
  have hsyrR : (syr^[nZero x] N : ℝ) ≤ x - 1 := le_trans hsyr_final hxx
  have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := by have := Nat.lt_floor_add_one x; linarith
  exact_mod_cast (lt_of_le_of_lt hsyrR hfloor).le

/-- ∃-form of `descent_passes_atX` (X-chase: `x₀ := X_descentPasses`). -/
theorem descent_passes :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ N ∈ (logUnifOdd y (y ^ alpha)).support,
        1.9 * (nZero x : ℝ) < (valSum N (nZero x) : ℝ) → passes ⌊x⌋₊ N :=
  ⟨X_descentPasses, descent_passes_atX⟩

/-- The `first_passage_nonescape` cutoff (X-chase): witness copied verbatim from the proof
of `first_passage_nonescape_atC` (`max x₀t x₀d` at the explicit upstream names). -/
noncomputable def X_firstPassNonescape : ℝ := max X_valSumTail X_descentPasses

/-- Universal-cutoff form of `first_passage_nonescape_atC` (X-chase).  This is the c7
branch of the stabilization min-tree at its explicit cutoff. -/
theorem first_passage_nonescape_atCX :
    ∀ x : ℝ, X_firstPassNonescape ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) := by
  have htail := valSum_lower_tail_atCX
  have hdesc := descent_passes_atX
  set C : ℝ := C_valSumGeom with hCdef
  have hC : 0 < C := C_valSumGeom_pos
  set x₀t : ℝ := X_valSumTail with hx₀tdef
  set x₀d : ℝ := X_descentPasses with hx₀ddef
  rw [show X_firstPassNonescape = max x₀t x₀d from rfl]
  intro x hx y hy
  have hxt : x₀t ≤ x := le_trans (le_max_left _ _) hx
  have hxd : x₀d ≤ x := le_trans (le_max_right _ _) hx
  have htail' := htail x hxt y hy
  have hsummable : ∀ (S : Set ℕ),
      Summable (fun N => ((logUnifOdd y (y ^ alpha)) N).toReal * Set.indicator S 1 N) := by
    intro S
    refine Summable.of_nonneg_of_le
      (fun N => mul_nonneg ENNReal.toReal_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) N))
      (fun N => ?_)
      (ENNReal.summable_toReal (logUnifOdd y (y ^ alpha)).tsum_coe_ne_top)
    have hind : Set.indicator S (1 : ℕ → ℝ) N ≤ 1 := by
      by_cases h : N ∈ S <;> simp [Set.indicator, h]
    calc ((logUnifOdd y (y ^ alpha)) N).toReal * Set.indicator S 1 N
        ≤ ((logUnifOdd y (y ^ alpha)) N).toReal * 1 :=
          mul_le_mul_of_nonneg_left hind ENNReal.toReal_nonneg
      _ = ((logUnifOdd y (y ^ alpha)) N).toReal := mul_one _
  refine le_trans ?_ htail'
  unfold PMF.expect
  refine Summable.tsum_le_tsum (fun N => ?_)
    (hsummable {N | ¬ passes ⌊x⌋₊ N})
    (hsummable {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)})
  by_cases hsupp : N ∈ (logUnifOdd y (y ^ alpha)).support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hp1 : ¬ passes ⌊x⌋₊ N
    · have hvle : (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ) := by
        by_contra hgt
        push Not at hgt
        exact hp1 (hdesc x hxd y hy N hsupp hgt)
      rw [Set.indicator_of_mem (show N ∈ {N | ¬ passes ⌊x⌋₊ N} from hp1),
          Set.indicator_of_mem
            (show N ∈ {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} from hvle)]
    · rw [Set.indicator_of_notMem
            (show N ∉ {N | ¬ passes ⌊x⌋₊ N} from not_not.mpr (not_not.mp hp1))]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) N
  · have h0 : (logUnifOdd y (y ^ alpha)) N = 0 := by
      rw [PMF.mem_support_iff] at hsupp; exact not_not.mp hsupp
    rw [h0]; simp

/-- `first_passage_nonescape` with the `c`-slot pinned to `c_valSumTail`; `C` and the
threshold stay existential. Sibling of the ratified `first_passage_nonescape` (which
delegates here). This is the c7 branch of the stabilization min-tree. -/
theorem first_passage_nonescape_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) :=
  -- Assembly of the C7 route lives in `first_passage_nonescape_atCX`; this is the ∃-form
  -- (X-chase: `x₀ := X_firstPassNonescape`).
  ⟨X_firstPassNonescape, first_passage_nonescape_atCX⟩

/-- `first_passage_nonescape` with the `c`-slot pinned to `c_valSumTail`; `C` and the
threshold stay existential. Sibling of the ratified `first_passage_nonescape` (which
delegates here). This is the c7 branch of the stabilization min-tree.
Now delegates to `first_passage_nonescape_atC` (big-C campaign, step 2:
`C := C_valSumGeom` — **this reifies C7**). -/
theorem first_passage_nonescape_explicit :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C * x ^ (-c_valSumTail) := by
  obtain ⟨x₀, h⟩ := first_passage_nonescape_atC
  exact ⟨C_valSumGeom, x₀, C_valSumGeom_pos, h⟩

-- RATIFY-C7: paper (1.19), §5 pp.20–21. Stated character-identically to the FIRST CONJUNCT of
-- `stabilization` below, which is where this content had been absorbed. Judge against p.20.
/-- **Paper (1.19)** — first-passage non-escape: a log-uniformly chosen odd `N_y` in the window
`[y, y^α]` fails ever to descend to `≤ x` with probability `≪ x^{-c}`.

This is node **C7**. It is stated here as its own theorem because Tao proves it separately
(§5 pp.20–21) and **C8's proof consumes it** — it had previously existed *only* as the first
conjunct of `stabilization`, i.e. absorbed into a downstream node's statement, which is precisely
how a blueprint node ends up owing a proof while naming no theorem of its own.
`stabilization` is WATCHED and is NOT touched; this sits beside it (always allowed).

**Route** (Tao pp.20–21). Every step but the first runs over already-proved machinery:
1. ⚠️ **The integral test** — `dTV(N_y mod 2^{n'}, unifOddMod n') ≪ 2^{-n'}` for the log-uniform
   window. **Not in Lean yet.** It is exactly the hypothesis Prop 1.9 (`valuation_dist`) takes,
   and it is the ONLY new analytic brick in this node. Tao: "a routine application of the
   integral test" (with plenty of room to spare).
2. Prop 1.9 (C5 ✅ axiom-clean) ⟹ `dTV(valVec N n₀, geomHalf.iid n₀) ≪ 2^{-c·n₀}`   — (5.4).
3. Lemma 2.2 (S3 ✅ axiom-clean; `geomHalf_tail_bound` is TWO-SIDED, so it covers this LOWER
   tail) ⟹ `P(|ā^{(n₀)}(N_y)| ≤ 1.9·n₀) ≪ 2^{-c·n₀} ≪ x^{-c}`   — (5.5).
4. Descent arithmetic: if `|ā^{(n₀)}| > 1.9·n₀` then by (1.5)/(1.7)
   `Syr^{n₀}(N_y) ≤ 3^{n₀}·2^{-1.9n₀}·x^{α³} + O(3^{n₀}) = O(x^{0.99}) ≤ x`, hence
   `T_x(N_y) ≤ n₀ < ∞`. Here `n₀ := ⌊log x / (10·log 2)⌋` (5.1), so `2^{n₀} ≍ x^{0.1}`.
 -/
theorem first_passage_nonescape :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C * x ^ (-c) := by
  obtain ⟨C, x₀, hC, h⟩ := first_passage_nonescape_explicit
  exact ⟨c_valSumTail, C, x₀, c_valSumTail_pos, hC, h⟩

-- NOTE (2026-07-15): **Proposition 1.11 `stabilization` (C9) RELOCATED to `Sec5/Stabilization.lean`**
-- (statement byte-identical / RATIFY-3 preserved).  Its proof composes C8 (`first_passage_approx`,
-- `Sec5/ApproxFormula.lean`) and C10 (`fine_scale_mixing`, `Sec6/MixingFromDecay.lean`), both of which
-- are DOWNSTREAM of this file, so the assembly cannot live here without an import cycle.  The statement
-- differ's `SEARCH_FILES` now includes `Sec5/Stabilization.lean`, so the WATCH followed the pin.

end TaoCollatz
