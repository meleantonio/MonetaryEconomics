/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBLiquidity.DebtDynamics

/-!
# Intertemporal MPCs in the general THANK

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), Chapter 5, pp. 10–12, especially p. 11, part (ii). The source is a
forthcoming manuscript chapter PDF. There is no published Version of Record or DOI yet.

The iMPC `dc_t/dŷ_T` is the response of consumption at `t` to a one-time unit change of disposable
income at `T`, all else fixed (`db_0 = 0`, real rate at its steady state). Under perfect foresight
the iMPCs are coefficients of a linear map on sequences `ℕ → ℝ`, so a unit impulse computes them.
The debt response is the unique bounded solution of (3) with `b_0 = 0`, and (2) gives consumption.

We write `a = βx` and `q = βx²` for a root `x` of (3) with `Θ = x + (βx)⁻¹`. In THANK,
`g = (1-λχ)/s`. Part (ii) of the unnumbered proposition holds `dc_0/dŷ_0` fixed but leaves the
compensating parameter unstated. Holding `g`, `x` and `β` fixed while varying `δ` with `χ` is a
**reduced-form reading not attributed to Bilbiie**.

## Main results

* `imW`, `im_w_rec`: the forward term of (4) for a unit impulse at `T`:
  `w_t = g(a-δ)a^{T-t}` (`t < T`), `ga` (`t = T`), `0` (`t > T`).
* `im_unique`: a bounded solution of `u_{t+1} = μu_t + f_t` with `|μ| > 1` is unique.
* `im_exists`: the recursion `b_{t+1} = xb_t + w_t` from `b_0 = 0` is a bounded solution of (3).
* `eq_5_6` (p. 10, part (i)): `dc_t/dŷ_T` equals the printed three-case formula (6) for every
  bounded solution of (3) with `b_0 = 0` (`impc`); `eq_5_6_thank`: the same with `x = x_b`,
  `g = (1-λχ)/s` and the Ch 4 `δ` under condition (1).
* `im_zero_zero` gives `dc_0/dŷ_0 = 1 - gβx`. At fixed positive `x, β` this pins down `g`
  (`im_zero_zero_eq_iff`). For `T = 0`, the entire path is independent of `δ`
  (`im_zero_independent`, `im_zero_after`).
* `im_diff_before`, `im_diff_at`, `im_diff_after` give exact differences in (6). Under
  `CompensatedIMPCParams`, the iMPC rises strictly in `δ` before a future shock and falls
  strictly at and after it (`im_delta_before`, `im_delta_at_or_after`).
* `CompensatedIMPCParams.ofThank` fixes `g = (1-λχ₀)/s` and `x = x_b` under (1). On `λχ < 1`,
  `im_delta_strictMonoOn` transfers the signs to `χ` (`im_comp_chi_before`,
  `im_comp_chi_at_or_after`). At `T = 0` the response is constant in `χ` (`im_comp_chi_zero`).
* Further consequences of (6) include geometric propagation at rate `x` after the shock
  (`im_after_geometric`, `im_after_step`, `im_diff_step`). For a future shock the absolute
  difference decreases strictly with lag for distinct coefficients (`im_diff_abs_strictAnti`).
  For `δ₁ < δ₂` the drop grows strictly with the horizon at impact and at each fixed lag
  (`im_drop_horizon_at`, `im_drop_horizon_lag`).
* `im_chi_one`, `im_chi_one_printed_ne`, `im_chi_one_printed_example` (p. 11): with `χ = 1`
  and `T = 0`, `dc_0/dŷ_0 = 1 - (1-λ)/s·βx_b` and `dc_t/dŷ_0 = (1-λ)/s(1-βx_b)x_b^t` for
  `t ≥ 1`; the printed `t = 0` value `1 - (1-λ)/s + (1-λ)/s(1-βx_b)(1-x_b)/(1-βx_b²)` is wrong.
* `im_example_xb`: `x_b = 1/2` at `β = s = 1/2`, `λ = 2/5` (the instance used above).
* `im_tank` (p. 12): TANK iMPCs `dc_T/dŷ_T = λχ + (1-λχ)(1-β)β^T`,
  `dc_t/dŷ_T = (1-λχ)(1-β)β^T` (`t ≠ T`), from permanent-income savers.

## Departures

* p. 11: the `χ = 1`, `t = 0` iMPC is printed `1 - (1-λ)/s + (1-λ)/s(1-βx_b)(1-x_b)/(1-βx_b²)`;
  (6) at `t = T = 0` gives `1 - (1-λ)/s·βx_b`; they differ by `(1-λ)/s·(1-βx_b)²x_b/(1-βx_b²)`.
* Without compensation, `im_chi_before` and `im_chi_after` still give the signs off impact
  under (1). At `t = T > 0` the response can then rise with `χ` (`im_chi_at_false`).
* p. 11: "Figure 1 plots the iMPCs" refers to Figure 2.
-/

namespace Bilbiie.Liquidity

open Bilbiie.THANK

/-- Bilbiie, Ch 5, eq. (6), p. 10: the printed iMPC `dc_t/dŷ_T` as a function of
`g = (1-λχ)/s`, `δ`, the stable root `x` and `β` (with `a = βx`, `q = βx²`). -/
noncomputable def impc (g δ x β : ℝ) (T t : ℕ) : ℝ :=
  if t < T then
    g * (δ - β * x) / (1 - β * x ^ 2) * (β * x) ^ (T - t) *
      (1 - x + x * (1 - β * x) * (β * x ^ 2) ^ t)
  else if t = T then
    1 - g * (β * x) - (δ - β * x) * x * g * (1 - β * x) * (1 - (β * x ^ 2) ^ T) /
      (1 - β * x ^ 2)
  else
    g * (1 - β * x) / (1 - β * x ^ 2) * x ^ (t - T) *
      (1 - x * δ + x * (δ - β * x) * (β * x ^ 2) ^ T)

/-- Bilbiie, Ch 5, eq. (4), p. 10: the forward term `g∑ₖ(βx)^{k+1}(dŷ_{t+k} - δdŷ_{t+k+1})` for a
unit impulse at `T`: `g(a-δ)a^{T-t}` before `T`, `ga` at `T`, zero after. -/
noncomputable def imW (g δ x β : ℝ) (T t : ℕ) : ℝ :=
  if t < T then g * (β * x - δ) * (β * x) ^ (T - t) else if t = T then g * (β * x) else 0

/-- Bilbiie, Ch 5, p. 10: the debt path `b_0 = 0`, `b_{t+1} = x b_t + w_t`. -/
noncomputable def imPath (g δ x β : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => x * imPath g δ x β T t + imW g δ x β T t

/-- Bilbiie, Ch 5, p. 10: the impulse forward term solves `w_{t+1} = (βx)⁻¹w_t + g(δy_{t+1} - y_t)`
for the unit impulse `y` at `T` (`β ≠ 0`, `x ≠ 0`). -/
theorem im_w_rec {g δ x β : ℝ} (hβ : β ≠ 0) (hx : x ≠ 0) (T t : ℕ) :
    imW g δ x β T (t + 1) = (β * x)⁻¹ * imW g δ x β T t +
      g * (δ * (if t + 1 = T then 1 else 0) - (if t = T then 1 else 0)) := by
  rcases Nat.lt_or_ge (t + 1) T with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, T = t + 1 + m + 1 := ⟨T - t - 2, by omega⟩
    have e1 : t + 1 + m + 1 - (t + 1) = m + 1 := by omega
    have e2 : t + 1 + m + 1 - t = m + 2 := by omega
    simp only [imW, show t + 1 < t + 1 + m + 1 by omega, show t < t + 1 + m + 1 by omega,
      show t + 1 ≠ t + 1 + m + 1 by omega, show t ≠ t + 1 + m + 1 by omega, ↓reduceIte, e1, e2]
    field_simp
    ring
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h
      simp only [imW, lt_irrefl, show t < t + 1 by omega, show t ≠ t + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, pow_one]
      field_simp
      ring
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with h' | h'
      · subst h'
        simp only [imW, show ¬ T + 1 < T by omega, lt_irrefl, show T + 1 ≠ T by omega,
          ↓reduceIte]
        field_simp
        ring
      · simp only [imW, show ¬ t + 1 < T by omega, show ¬ t < T by omega,
          show t + 1 ≠ T by omega, show t ≠ T by omega, ↓reduceIte]
        ring

/-- Bilbiie, Ch 5, p. 10: the impulse forward term is bounded when `0 ≤ βx ≤ 1`. -/
theorem im_w_bounded {g δ x β : ℝ} (ha0 : 0 ≤ β * x) (ha1 : β * x ≤ 1) (T t : ℕ) :
    |imW g δ x β T t| ≤ |g| * |β * x - δ| + |g| * |β * x| := by
  have h0 : 0 ≤ |g| * |β * x - δ| := by positivity
  have h1 : 0 ≤ |g| * |β * x| := by positivity
  unfold imW
  split_ifs
  · rw [abs_mul, abs_mul, abs_pow]
    have : |β * x| ^ (T - t) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg ha0]; exact ha1)
    have := mul_le_of_le_one_right h0 this
    linarith
  · rw [abs_mul]; linarith
  · simp only [abs_zero]; linarith

/-- Bilbiie, Ch 5, p. 10: with `|μ| > 1`, two bounded solutions of `u_{t+1} = μu_t + f_t`
coincide. -/
theorem im_unique {μ : ℝ} (hμ : 1 < |μ|) {u v f : ℕ → ℝ} (hu : ∀ t, u (t + 1) = μ * u t + f t)
    (hv : ∀ t, v (t + 1) = μ * v t + f t) (hub : ∃ M, ∀ t, |u t| ≤ M)
    (hvb : ∃ M, ∀ t, |v t| ≤ M) : u = v := by
  obtain ⟨Mu, hMu⟩ := hub
  obtain ⟨Mv, hMv⟩ := hvb
  have he : ∀ t, u t - v t = μ ^ t * (u 0 - v 0) := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [hu n, hv n, pow_succ]; linear_combination μ * ih
  have h0 : u 0 - v 0 = 0 := by
    by_contra hne
    have hpos : 0 < |u 0 - v 0| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((Mu + Mv) / |u 0 - v 0|) hμ
    have hb : |u n - v n| ≤ Mu + Mv := (abs_sub _ _).trans (add_le_add (hMu n) (hMv n))
    rw [he n, abs_mul, abs_pow] at hb
    rw [div_lt_iff₀ hpos] at hn
    linarith
  funext t
  have := he t
  rw [h0, mul_zero, sub_eq_zero] at this
  exact this

/-- Bilbiie, Ch 5, p. 10: the closed form of the debt response before and at the shock date:
for `t ≤ T`, `b_t = g(a-δ)a^{T-t+1}(1-q^t)/(1-q)` (`a = βx`, `q = βx²`). -/
theorem im_b_before {g δ x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) {T : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hrec : ∀ t, b (t + 1) = x * b t + imW g δ x β T t) :
    ∀ t, t ≤ T → b t = g * (β * x - δ) * (β * x) ^ (T - t + 1) *
      (1 - (β * x ^ 2) ^ t) / (1 - β * x ^ 2) := by
  intro t
  induction t with
  | zero => intro _; simp [hb0]
  | succ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, T = n + 1 + m := ⟨T - n - 1, by omega⟩
    have e1 : n + 1 + m - n + 1 = m + 2 := by omega
    have e2 : n + 1 + m - (n + 1) + 1 = m + 1 := by omega
    have e3 : n + 1 + m - n = m + 1 := by omega
    rw [hrec n, ih (by omega), e1, e2]
    simp only [imW, show n < n + 1 + m by omega, ↓reduceIte, e3]
    have hq' : 1 - x ^ 2 * β ≠ 0 := by rw [mul_comm]; exact hq
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 10: after the shock date the debt response decays at rate `x`:
`b_{T+1+m} = x^m (x b_T + ga)`. -/
theorem im_b_after {g δ x β : ℝ} {T : ℕ} {b : ℕ → ℝ}
    (hrec : ∀ t, b (t + 1) = x * b t + imW g δ x β T t) (m : ℕ) :
    b (T + 1 + m) = x ^ m * (x * b T + g * (β * x)) := by
  induction m with
  | zero =>
    rw [hrec T]
    simp [imW]
  | succ n ih =>
    rw [show T + 1 + (n + 1) = T + 1 + n + 1 by omega, hrec, ih]
    simp only [imW, show ¬ T + 1 + n < T by omega, show T + 1 + n ≠ T by omega, ↓reduceIte]
    ring

/-- Bilbiie, Ch 5, eq. (6), p. 10, part (i) of the proposition: let `x > 0` with `x < 1` and
`βx < 1` (`β > 0`) be the stable root of (3), `Θ = x + (βx)⁻¹`. For every bounded solution of
`b_{t+2} - Θb_{t+1} + β⁻¹b_t = g(δy_{t+1} - y_t)` with `b_0 = 0` and the unit impulse `y` at
`T`, consumption `c_t = y_t + β⁻¹b_t - b_{t+1}` (eq. (2)) equals the printed iMPC (6). -/
theorem eq_5_6 {g δ x β : ℝ} (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1) (ha1 : β * x < 1)
    {T : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0) (hbb : ∃ M, ∀ t, |b t| ≤ M)
    (hb : ∀ t, b (t + 2) - (x + (β * x)⁻¹) * b (t + 1) + β⁻¹ * b t =
      g * (δ * (if t + 1 = T then 1 else 0) - (if t = T then 1 else 0))) (t : ℕ) :
    (if t = T then 1 else 0) + β⁻¹ * b t - b (t + 1) = impc g δ x β T t := by
  have ha0 : 0 < β * x := mul_pos hβ hx0
  have hq1 : β * x ^ 2 < 1 := by nlinarith
  have hq : 1 - β * x ^ 2 ≠ 0 := by linarith
  have hμ : 1 < |(β * x)⁻¹| := by
    rw [abs_of_pos (inv_pos.mpr ha0)]; exact one_lt_inv_iff₀.mpr ⟨ha0, ha1⟩
  -- the quasi-difference `b_{t+1} - x b_t` is the forward term
  have hw : (fun t => b (t + 1) - x * b t) = imW g δ x β T := by
    apply im_unique hμ (f := fun t => g * (δ * (if t + 1 = T then 1 else 0) -
      (if t = T then 1 else 0)))
    · intro t
      have e := hb t
      have hxβ : (β * x)⁻¹ * x = β⁻¹ := by field_simp
      linear_combination e + b t * hxβ
    · exact im_w_rec hβ.ne' hx0.ne' T
    · obtain ⟨M, hM⟩ := hbb
      exact ⟨M + |x| * M, fun t => (abs_sub _ _).trans (by
        rw [abs_mul]; exact add_le_add (hM _) (mul_le_mul_of_nonneg_left (hM t) (abs_nonneg x)))⟩
    · exact ⟨_, im_w_bounded ha0.le ha1.le T⟩
  have hrec : ∀ t, b (t + 1) = x * b t + imW g δ x β T t := fun t => by
    rw [← hw]; ring
  have hbefore := im_b_before hq hb0 hrec
  rcases lt_trichotomy t T with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, T = t + 1 + m := ⟨T - t - 1, by omega⟩
    have e1 : t + 1 + m - t + 1 = m + 2 := by omega
    have e3 : t + 1 + m - t = m + 1 := by omega
    rw [hrec t, hbefore t (by omega), e1]
    simp only [impc, imW, h, ↓reduceIte, show t ≠ t + 1 + m by omega, e3]
    field_simp
    ring
  · subst h
    rw [hrec t, hbefore t le_rfl]
    simp only [impc, imW, lt_irrefl, ↓reduceIte, Nat.sub_self, zero_add, pow_one]
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, t = T + 1 + m := ⟨t - T - 1, by omega⟩
    have e3 : T + 1 + m - T = m + 1 := by omega
    rw [im_b_after hrec m, show T + 1 + m + 1 = T + 1 + (m + 1) by omega, im_b_after hrec (m + 1),
      hbefore T le_rfl]
    simp only [impc, show ¬ T + 1 + m < T by omega, show T + 1 + m ≠ T by omega, ↓reduceIte,
      e3, Nat.sub_self, zero_add, pow_one]
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 10: existence for (6): the recursion `b_0 = 0`, `b_{t+1} = xb_t + w_t` is a
bounded solution of `b_{t+2} - Θb_{t+1} + β⁻¹b_t = g(δy_{t+1} - y_t)` (`Θ = x + (βx)⁻¹`). -/
theorem im_exists {g δ x β : ℝ} (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1) (ha1 : β * x < 1)
    (T : ℕ) : imPath g δ x β T 0 = 0 ∧ (∃ M, ∀ t, |imPath g δ x β T t| ≤ M) ∧
      ∀ t, imPath g δ x β T (t + 2) - (x + (β * x)⁻¹) * imPath g δ x β T (t + 1) +
        β⁻¹ * imPath g δ x β T t =
          g * (δ * (if t + 1 = T then 1 else 0) - (if t = T then 1 else 0)) := by
  have ha0 : 0 < β * x := mul_pos hβ hx0
  set W := |g| * |β * x - δ| + |g| * |β * x|
  have hW : 0 ≤ W := by positivity
  refine ⟨rfl, ⟨W / (1 - x), fun t => ?_⟩, fun t => ?_⟩
  · have hx' : 0 < 1 - x := by linarith
    induction t with
    | zero => simp only [imPath, abs_zero]; positivity
    | succ n ih =>
      simp only [imPath]
      have hq : (1 - x) * (W / (1 - x)) = W := by field_simp
      calc |x * imPath g δ x β T n + imW g δ x β T n|
          ≤ |x * imPath g δ x β T n| + |imW g δ x β T n| := abs_add_le _ _
        _ ≤ x * (W / (1 - x)) + W := by
            rw [abs_mul, abs_of_pos hx0]
            exact add_le_add (mul_le_mul_of_nonneg_left ih hx0.le)
              (im_w_bounded ha0.le ha1.le T n)
        _ = W / (1 - x) := by linarith
  · have h2 : imPath g δ x β T (t + 2) = x * imPath g δ x β T (t + 1) + imW g δ x β T (t + 1) :=
      rfl
    have h1 : imPath g δ x β T (t + 1) = x * imPath g δ x β T t + imW g δ x β T t := rfl
    rw [h2, im_w_rec hβ.ne' hx0.ne', h1]
    have hxβ : (β * x)⁻¹ * x = β⁻¹ := by field_simp
    linear_combination (-imPath g δ x β T t) * hxβ

/-- Bilbiie, Ch 5, eq. (6), p. 10, in the THANK parameters: under condition (1) (with
`0 < s < 1`, `0 < λ < 1`, `β > 0`), for every bounded perfect-foresight solution of (3) with
`b_0 = 0` and the iMPC forcing `(1-λχ)/s(δdŷ_{t+1} - dŷ_t)` for a unit impulse at `T`,
`dc_t/dŷ_T` is the printed (6) with `x = x_b`. -/
theorem eq_5_6_thank {s lam β χ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {T : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hbb : ∃ M, ∀ t, |b t| ≤ M)
    (hb : ∀ t, b (t + 2) - theta s lam β * b (t + 1) + β⁻¹ * b t =
      (1 - lam * χ) / s * (delta s lam χ * (if t + 1 = T then 1 else 0) -
        (if t = T then 1 else 0))) (t : ℕ) :
    (if t = T then 1 else 0) + β⁻¹ * b t - b (t + 1) =
      impc ((1 - lam * χ) / s) (delta s lam χ) (xb s lam β) β T t := by
  obtain ⟨hx0, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  have ha1 := (dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1).2
  have hΘ : theta s lam β = xb s lam β + (β * xb s lam β)⁻¹ := by
    rw [← dd_xbBig_eq hs0 hl hl1.le hβ, (dd_xb_roots hs0 hl hl1.le hβ).1]
  rw [hΘ] at hb
  exact eq_5_6 hβ hx0 hx1 ha1 hb0 hbb hb t

/-- Bilbiie, Ch 5, p. 11, part (ii) of the proposition, `t < T`: under condition (1) the iMPC
`dc_t/dŷ_T` is strictly increasing in the cyclicality of inequality `χ` (on `λχ < 1`). -/
theorem im_chi_before {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {T t : ℕ} (htT : t < T) :
    StrictMonoOn (fun χ => impc ((1 - lam * χ) / s) (delta s lam χ) (xb s lam β) β T t)
      {χ | lam * χ < 1} := by
  obtain ⟨hx0, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  obtain ⟨ha0, ha1⟩ := dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1
  have hv := dd_v_pos hs0 hs1 hl hl1 hβ h1
  set x := xb s lam β
  have hq1 : β * x ^ 2 < 1 := by nlinarith
  set K := (β * x) ^ (T - t) * (1 - x + x * (1 - β * x) * (β * x ^ 2) ^ t) / (1 - β * x ^ 2)
  have hK : 0 < K := by
    apply div_pos _ (by linarith)
    apply mul_pos (pow_pos ha0 _)
    have : 0 ≤ x * (1 - β * x) * (β * x ^ 2) ^ t :=
      mul_nonneg (mul_nonneg hx0.le (by linarith)) (pow_nonneg (by positivity) _)
    linarith
  have key : ∀ χ, lam * χ < 1 → impc ((1 - lam * χ) / s) (delta s lam χ) x β T t =
      (1 - lam * χ + (χ - 1) * (1 - s) - β * x * (1 - lam * χ)) / s * K := by
    intro χ hχ
    have hc : 1 - lam * χ ≠ 0 := by linarith
    simp only [impc, htT, ↓reduceIte, K]
    unfold delta
    field_simp
  intro χ1 h1' χ2 h2' h12
  simp only
  rw [key χ1 h1', key χ2 h2']
  apply mul_lt_mul_of_pos_right _ hK
  apply div_lt_div_of_pos_right _ hs0
  nlinarith

/-- Bilbiie, Ch 5, p. 11, part (ii) of the proposition, `t > T`: under condition (1) the iMPC
`dc_t/dŷ_T` is strictly decreasing in `χ` (on `λχ < 1`), with no compensation needed. -/
theorem im_chi_after {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {T t : ℕ} (htT : T < t) :
    StrictAntiOn (fun χ => impc ((1 - lam * χ) / s) (delta s lam χ) (xb s lam β) β T t)
      {χ | lam * χ < 1} := by
  obtain ⟨hx0, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  obtain ⟨ha0, ha1⟩ := dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1
  have hv := dd_v_pos hs0 hs1 hl hl1 hβ h1
  set x := xb s lam β
  have hq0 : 0 < β * x ^ 2 := by positivity
  have hq1 : β * x ^ 2 < 1 := by nlinarith
  set Q := (β * x ^ 2) ^ T
  have hQ0 : 0 ≤ Q := pow_nonneg hq0.le _
  have hQ1 : Q ≤ 1 := pow_le_one₀ hq0.le hq1.le
  set K := (1 - β * x) / (1 - β * x ^ 2) * x ^ (t - T)
  have hK : 0 < K := mul_pos (div_pos (by linarith) (by linarith)) (pow_pos hx0 _)
  have key : ∀ χ, lam * χ < 1 → impc ((1 - lam * χ) / s) (delta s lam χ) x β T t =
      K * (((1 - lam * χ) - x * (1 - lam * χ + (χ - 1) * (1 - s)) +
        x * Q * ((1 - lam * χ + (χ - 1) * (1 - s)) - β * x * (1 - lam * χ))) / s) := by
    intro χ hχ
    have hc : 1 - lam * χ ≠ 0 := by linarith
    simp only [impc, show ¬ t < T by omega, show t ≠ T by omega, ↓reduceIte, K, Q]
    unfold delta
    field_simp
  -- the slope in `χ` is at most `-λ(1 - βx²) < 0`
  have hslope : -lam - x * (1 - s - lam) + x * Q * (1 - s - lam + β * x * lam) < 0 := by
    have e : -lam - x * (1 - s - lam) + x * Q * (1 - s - lam + β * x * lam) =
        -lam + x * (1 - Q) * (lam - (1 - s)) + β * x ^ 2 * Q * lam := by ring
    have h2 : x * (1 - Q) * (lam - (1 - s)) ≤ x * (1 - Q) * (lam * (β * x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hx0.le (by linarith))
    have h3 : x * (1 - Q) * (lam * (β * x)) = lam * (β * x ^ 2) * (1 - Q) := by ring
    nlinarith
  intro χ1 h1' χ2 h2' h12
  simp only
  rw [key χ1 h1', key χ2 h2']
  apply mul_lt_mul_of_pos_left _ hK
  apply div_lt_div_of_pos_right _ hs0
  nlinarith

/-- Bilbiie, Ch 5, p. 10: at `β = s = 1/2`, `λ = 2/5` (condition (1) holds: `(1-s)/λ = 5/4`),
`Θ = 9/2` and the stable root is `x_b = 1/2`. -/
theorem im_example_xb :
    theta (1 / 2) (2 / 5) (1 / 2) = 9 / 2 ∧ xb (1 / 2) (2 / 5) (1 / 2) = 1 / 2 := by
  have ht : theta (1 / 2) (2 / 5) (1 / 2) = 9 / 2 := by unfold theta; norm_num
  refine ⟨ht, ?_⟩
  unfold xb
  rw [ht, show (9 / 2 : ℝ) ^ 2 - 4 * (1 / 2)⁻¹ = (7 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Bilbiie, Ch 5, p. 11, part (ii) at `t = T > 0` (counterexample): without the unspecified
compensation the claim "decreasing with `χ` when `t ≥ T > 0`" fails at `t = T`. At
`β = s = 1/2`, `λ = 2/5` (`x_b = 1/2`, condition (1) holds) and `T = 1`, `dc_1/dŷ_1` is `29/80`
at `χ = 1` and `31/80` at `χ = 3/2`. -/
theorem im_chi_at_false :
    1 - (1 / 2 : ℝ) < (1 - 1 / 2) / (2 / 5) ∧
      impc ((1 - 2 / 5 * 1) / (1 / 2)) (delta (1 / 2) (2 / 5) 1) (xb (1 / 2) (2 / 5) (1 / 2))
        (1 / 2) 1 1 = 29 / 80 ∧
      impc ((1 - 2 / 5 * (3 / 2)) / (1 / 2)) (delta (1 / 2) (2 / 5) (3 / 2))
        (xb (1 / 2) (2 / 5) (1 / 2)) (1 / 2) 1 1 = 31 / 80 := by
  rw [im_example_xb.2]
  refine ⟨by norm_num, ?_, ?_⟩ <;>
  · simp only [impc, lt_irrefl, ↓reduceIte]
    unfold delta
    norm_num

/-! ## Compensation in (6) -/

/-- The fixed parameters of the compensated comparison. The varying coefficient `δ` is free. -/
structure CompensatedIMPCParams where
  g : ℝ
  x : ℝ
  β : ℝ
  hg : 0 < g
  hx0 : 0 < x
  hx1 : x < 1
  hβ : 0 < β
  ha1 : β * x < 1

/-- Fix the scale at the reference value `χ₀` and the stable root under condition (1). -/
noncomputable def CompensatedIMPCParams.ofThank (s lam β χ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hl : 0 < lam) (hl1 : lam < 1) (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam)
    (hχ₀ : lam * χ₀ < 1) : CompensatedIMPCParams where
  g := (1 - lam * χ₀) / s
  x := xb s lam β
  β := β
  hg := div_pos (sub_pos.mpr hχ₀) hs0
  hx0 := dd_xb_pos hs0 hl hl1.le hβ
  hx1 := ((dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1).2
  hβ := hβ
  ha1 := (dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1).2

/-- The geometric factor `q = βx²` lies strictly between zero and one. -/
theorem CompensatedIMPCParams.q_bounds (p : CompensatedIMPCParams) :
    0 < p.β * p.x ^ 2 ∧ p.β * p.x ^ 2 < 1 := by
  rw [sq, ← mul_assoc]
  exact ⟨mul_pos (mul_pos p.hβ p.hx0) p.hx0,
    (mul_lt_of_lt_one_right (mul_pos p.hβ p.hx0) p.hx1).trans p.ha1⟩

/-- The time-0 contemporaneous MPC in (6) is independent of `δ`. -/
theorem im_zero_zero (g δ x β : ℝ) : impc g δ x β 0 0 = 1 - g * (β * x) := by
  simp [impc]

/-- At fixed positive `β` and `x`, matching `dc_0/dŷ_0` is equivalent to matching the scale `g`. -/
theorem im_zero_zero_eq_iff {g₁ g₂ δ₁ δ₂ x β : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    impc g₁ δ₁ x β 0 0 = impc g₂ δ₂ x β 0 0 ↔ g₁ = g₂ := by
  rw [im_zero_zero, im_zero_zero, sub_right_inj, mul_left_inj' (mul_pos hβ hx).ne']

/-- Before the shock, the change in (6) is proportional to `δ₂ - δ₁`. -/
theorem im_diff_before {g δ₁ δ₂ x β : ℝ} {T t : ℕ} (htT : t < T) :
    impc g δ₂ x β T t - impc g δ₁ x β T t =
      (δ₂ - δ₁) * g / (1 - β * x ^ 2) * (β * x) ^ (T - t) *
        (1 - x + x * (1 - β * x) * (β * x ^ 2) ^ t) := by
  simp only [impc, htT, ↓reduceIte]
  ring

/-- At impact the change has factors `δ₁ - δ₂` and `1 - q^T`. -/
theorem im_diff_at (g δ₁ δ₂ x β : ℝ) (T : ℕ) :
    impc g δ₂ x β T T - impc g δ₁ x β T T =
      (δ₁ - δ₂) * (x * g * (1 - β * x) / (1 - β * x ^ 2)) * (1 - (β * x ^ 2) ^ T) := by
  simp only [impc, lt_irrefl, ↓reduceIte]
  ring

/-- After the shock the change carries the additional factor `x^(t-T)`. -/
theorem im_diff_after {g δ₁ δ₂ x β : ℝ} {T t : ℕ} (htT : T < t) :
    impc g δ₂ x β T t - impc g δ₁ x β T t =
      x ^ (t - T) * ((δ₁ - δ₂) * (x * g * (1 - β * x) / (1 - β * x ^ 2)) *
        (1 - (β * x ^ 2) ^ T)) := by
  simp only [impc, htT.not_gt, htT.ne', ↓reduceIte]
  ring

/-- The compensated difference propagates geometrically starting at impact itself. -/
theorem im_diff_at_or_after {g δ₁ δ₂ x β : ℝ} {T t : ℕ} (htT : T ≤ t) :
    impc g δ₂ x β T t - impc g δ₁ x β T t =
      x ^ (t - T) * (impc g δ₂ x β T T - impc g δ₁ x β T T) := by
  rcases htT.eq_or_lt with rfl | h
  · rw [Nat.sub_self, pow_zero, one_mul]
  · rw [im_diff_after h, im_diff_at]

/-- For a shock at zero the whole path is independent of `δ`, even before cancelling `1 - q`. -/
theorem im_zero_independent (g δ₁ δ₂ x β : ℝ) (t : ℕ) :
    impc g δ₁ x β 0 t = impc g δ₂ x β 0 t := by
  rw [← sub_eq_zero, im_diff_at_or_after (Nat.zero_le t), im_zero_zero, im_zero_zero,
    sub_self, mul_zero]

/-- After a shock at zero, the common path simplifies when `1 - q ≠ 0`. -/
theorem im_zero_after {g δ x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    impc g δ x β 0 t = g * (1 - β * x) * x ^ t := by
  simp only [impc, Nat.not_lt_zero, Nat.ne_of_gt ht, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one]
  rw [show 1 - x * δ + x * (δ - β * x) = 1 - β * x ^ 2 by ring, mul_right_comm,
    div_mul_cancel₀ _ hq]

/-! ## Horizon and sign of the compensated change -/

/-- For `δ₁ < δ₂`, the impact drop increases strictly with the horizon, starting at zero. -/
theorem im_drop_horizon_at (p : CompensatedIMPCParams) {δ₁ δ₂ : ℝ} (hδ : δ₁ < δ₂) :
    StrictMono (fun T => impc p.g δ₁ p.x p.β T T - impc p.g δ₂ p.x p.β T T) := by
  intro T₁ T₂ hT
  simp only [im_diff_at]
  obtain ⟨hq0, hq1⟩ := p.q_bounds
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (pow_right_strictAnti₀ hq0 hq1 hT) 1)
    (mul_pos (sub_pos.mpr hδ)
      (div_pos (mul_pos (mul_pos p.hx0 p.hg) (sub_pos.mpr p.ha1)) (sub_pos.mpr hq1)))

/-- At any fixed lag `k`, the drop is `x^k` times the impact drop and hence increases with `T`. -/
theorem im_drop_horizon_lag (p : CompensatedIMPCParams) {δ₁ δ₂ : ℝ} (hδ : δ₁ < δ₂) (k : ℕ) :
    StrictMono (fun T => impc p.g δ₁ p.x p.β T (T + k) - impc p.g δ₂ p.x p.β T (T + k)) := by
  intro T₁ T₂ hT
  simp only [im_diff_at_or_after (Nat.le_add_right _ k), Nat.add_sub_cancel_left]
  exact mul_lt_mul_of_pos_left (im_drop_horizon_at p hδ hT) (pow_pos p.hx0 k)

/-- With the time-0 MPC fixed, a higher `δ` strictly raises consumption before the shock. -/
theorem im_delta_before (p : CompensatedIMPCParams) {T t : ℕ} (htT : t < T) :
    StrictMono (fun δ => impc p.g δ p.x p.β T t) := by
  intro δ₁ δ₂ hδ
  rw [← sub_pos, im_diff_before htT]
  obtain ⟨hq0, hq1⟩ := p.q_bounds
  exact mul_pos
    (mul_pos (div_pos (mul_pos (sub_pos.mpr hδ) p.hg) (sub_pos.mpr hq1))
      (pow_pos (mul_pos p.hβ p.hx0) _))
    (add_pos (sub_pos.mpr p.hx1)
      (mul_pos (mul_pos p.hx0 (sub_pos.mpr p.ha1)) (pow_pos hq0 _)))

/-- The impact drop is strictly positive for a positive horizon because it vanishes at zero. -/
theorem im_delta_at (p : CompensatedIMPCParams) {T : ℕ} (hT : 0 < T) :
    StrictAnti (fun δ => impc p.g δ p.x p.β T T) := by
  intro δ₁ δ₂ hδ
  simpa only [im_zero_zero, sub_self, sub_pos] using im_drop_horizon_at p hδ hT

/-- At and after a future shock the iMPC is strictly decreasing in `δ` at fixed `g, x, β`. -/
theorem im_delta_at_or_after (p : CompensatedIMPCParams) {T t : ℕ} (hT : 0 < T) (htT : T ≤ t) :
    StrictAnti (fun δ => impc p.g δ p.x p.β T t) := by
  intro δ₁ δ₂ hδ
  rw [← sub_pos, im_diff_at_or_after htT]
  exact mul_pos (pow_pos p.hx0 _) (sub_pos.mpr (im_delta_at p hT hδ))

/-- In particular, the strict decrease persists at every date strictly after a future shock. -/
theorem im_delta_after (p : CompensatedIMPCParams) {T t : ℕ} (hT : 0 < T) (htT : T < t) :
    StrictAnti (fun δ => impc p.g δ p.x p.β T t) :=
  im_delta_at_or_after p hT htT.le

/-- The Ch 4 coefficient increases strictly on `λχ < 1`. Only the upper bounds on `s, λ`
are needed for this step. -/
theorem im_delta_strictMonoOn {s lam : ℝ} (hs1 : s < 1) (hl1 : lam < 1) :
    StrictMonoOn (delta s lam) {χ | lam * χ < 1} := by
  intro χ₁ hχ₁ χ₂ hχ₂ hχ
  unfold delta
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (sub_pos.mpr hχ₁) (sub_pos.mpr hχ₂), ← sub_pos]
  convert mul_pos (mul_pos (sub_pos.mpr hχ) (sub_pos.mpr hs1)) (sub_pos.mpr hl1) using 1
  ring

/-- Reduced-form reading of part (ii) before the shock. Only `δ` varies with `χ`. -/
theorem im_comp_chi_before {s lam β χ₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hl1 : lam < 1) (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) (hχ₀ : lam * χ₀ < 1)
    {T t : ℕ} (htT : t < T) :
    StrictMonoOn (fun χ => impc ((1 - lam * χ₀) / s) (delta s lam χ) (xb s lam β) β T t)
      {χ | lam * χ < 1} := by
  let p := CompensatedIMPCParams.ofThank s lam β χ₀ hs0 hs1 hl hl1 hβ h1 hχ₀
  exact (im_delta_before p htT).comp_strictMonoOn (im_delta_strictMonoOn hs1 hl1)

/-- Reduced-form reading of part (ii) at impact and thereafter for a future shock. -/
theorem im_comp_chi_at_or_after {s lam β χ₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hl1 : lam < 1) (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) (hχ₀ : lam * χ₀ < 1)
    {T t : ℕ} (hT : 0 < T) (htT : T ≤ t) :
    StrictAntiOn (fun χ => impc ((1 - lam * χ₀) / s) (delta s lam χ) (xb s lam β) β T t)
      {χ | lam * χ < 1} := by
  let p := CompensatedIMPCParams.ofThank s lam β χ₀ hs0 hs1 hl hl1 hβ h1 hχ₀
  exact (im_delta_at_or_after p hT htT).comp_strictMonoOn (im_delta_strictMonoOn hs1 hl1)

/-- At `T = 0`, varying `χ` through `δ` alone leaves every iMPC unchanged. -/
theorem im_comp_chi_zero (g s lam x β χ₁ χ₂ : ℝ) (t : ℕ) :
    impc g (delta s lam χ₁) x β 0 t = impc g (delta s lam χ₂) x β 0 t :=
  im_zero_independent g _ _ x β t

/-! ## Persistence after the shock -/

/-- From the first post-shock date onward the iMPC follows a geometric path with ratio `x`. -/
theorem im_after_geometric {g δ x β : ℝ} {T k : ℕ} (hk : 1 ≤ k) :
    impc g δ x β T (T + k) = x ^ (k - 1) * impc g δ x β T (T + 1) := by
  have ht : T < T + k := Nat.lt_add_of_pos_right hk
  have ht₁ : T < T + 1 := Nat.lt_succ_self T
  simp only [impc, ht.not_gt, ht.ne', ht₁.not_gt, ht₁.ne', ↓reduceIte,
    Nat.add_sub_cancel_left, pow_one]
  rw [show x ^ k = x ^ (k - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hk]]
  ring

/-- Each additional post-shock period multiplies the response by `x`. -/
theorem im_after_step {g δ x β : ℝ} {T k : ℕ} (hk : 1 ≤ k) :
    impc g δ x β T (T + k + 1) = x * impc g δ x β T (T + k) := by
  rw [Nat.add_assoc, im_after_geometric (Nat.le_succ_of_le hk), im_after_geometric hk,
    Nat.succ_sub_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]

/-- The compensated difference has the same one-period propagation factor. -/
theorem im_diff_step {g δ₁ δ₂ x β : ℝ} {T k : ℕ} (hk : 1 ≤ k) :
    impc g δ₂ x β T (T + k + 1) - impc g δ₁ x β T (T + k + 1) =
      x * (impc g δ₂ x β T (T + k) - impc g δ₁ x β T (T + k)) := by
  rw [im_after_step hk, im_after_step hk, mul_sub]

/-- For distinct coefficients and a future shock, the magnitude of the compensated difference
decreases strictly in the lag, including the step from impact to the first post-shock date. -/
theorem im_diff_abs_strictAnti (p : CompensatedIMPCParams) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≠ δ₂)
    {T : ℕ} (hT : 0 < T) :
    StrictAnti (fun k => |impc p.g δ₂ p.x p.β T (T + k) - impc p.g δ₁ p.x p.β T (T + k)|) := by
  intro k₁ k₂ hk
  simp only [im_diff_at_or_after (Nat.le_add_right _ _), Nat.add_sub_cancel_left, abs_mul,
    abs_pow, abs_of_pos p.hx0]
  exact mul_lt_mul_of_pos_right (pow_right_strictAnti₀ p.hx0 p.hx1 hk)
    (abs_pos.mpr (sub_ne_zero.mpr ((im_delta_at p hT).injective.ne hδ.symm)))

/-! ## Special cases -/

/-- Bilbiie, Ch 5, p. 11: with acyclical inequality `χ = 1` (so `δ = 1`, `g = (1-λ)/s`) and a
shock at `T = 0`, (6) gives `dc_0/dŷ_0 = 1 - gβx` and `dc_t/dŷ_0 = g(1-βx)x^t` for `t ≥ 1`
(when `1 - βx² ≠ 0`). -/
theorem im_chi_one {s lam x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) :
    delta s lam 1 = 1 ∧
      impc ((1 - lam * 1) / s) (delta s lam 1) x β 0 0 = 1 - (1 - lam) / s * (β * x) ∧
      ∀ t, 1 ≤ t → impc ((1 - lam * 1) / s) (delta s lam 1) x β 0 t =
        (1 - lam) / s * (1 - β * x) * x ^ t := by
  have hd : delta s lam 1 = 1 := by simp [delta]
  refine ⟨hd, ?_, fun t ht => ?_⟩
  · simp only [impc, lt_irrefl, ↓reduceIte, hd, pow_zero, sub_self, mul_zero, zero_div,
      sub_zero, mul_one]
  · simp only [impc, Nat.not_lt_zero, show t ≠ 0 by omega, ↓reduceIte, hd, pow_zero,
      Nat.sub_zero, mul_one]
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 11 (printed error): the printed `χ = 1`, `t = 0` iMPC
`1 - g + g(1-βx)(1-x)/(1-βx²)` differs from the value of (6), `1 - gβx`, by
`-g(1-βx)²x/(1-βx²)`, so it is wrong whenever `g ≠ 0`, `x ≠ 0` and `βx ≠ 1`. -/
theorem im_chi_one_printed_ne {g x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0)
    (ha : β * x ≠ 1) :
    (1 - g + g * (1 - β * x) * (1 - x) / (1 - β * x ^ 2)) - (1 - g * (β * x)) =
        -(g * (1 - β * x) ^ 2 * x / (1 - β * x ^ 2)) ∧
      1 - g + g * (1 - β * x) * (1 - x) / (1 - β * x ^ 2) ≠ 1 - g * (β * x) := by
  have e : (1 - g + g * (1 - β * x) * (1 - x) / (1 - β * x ^ 2)) - (1 - g * (β * x)) =
      -(g * (1 - β * x) ^ 2 * x / (1 - β * x ^ 2)) := by
    field_simp
    ring
  refine ⟨e, fun h => ?_⟩
  rw [h, sub_self, eq_comm, neg_eq_zero] at e
  have ha' : 1 - β * x ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hg (pow_ne_zero 2 ha')) hx) hq e

/-- Bilbiie, Ch 5, p. 11 (printed error, instance): at `β = s = 1/2`, `λ = 2/5` (`x_b = 1/2`),
the printed `χ = 1`, `t = 0` iMPC is `11/35`, while (6) gives `7/10`. -/
theorem im_chi_one_printed_example :
    1 - (1 - 2 / 5) / (1 / 2) + (1 - 2 / 5) / (1 / 2) * (1 - 1 / 2 * xb (1 / 2) (2 / 5) (1 / 2)) *
        (1 - xb (1 / 2) (2 / 5) (1 / 2)) / (1 - 1 / 2 * xb (1 / 2) (2 / 5) (1 / 2) ^ 2) =
        (11 / 35 : ℝ) ∧
      impc ((1 - 2 / 5 * 1) / (1 / 2)) (delta (1 / 2) (2 / 5) 1) (xb (1 / 2) (2 / 5) (1 / 2))
        (1 / 2) 0 0 = 7 / 10 := by
  rw [im_example_xb.2]
  constructor
  · norm_num
  · simp only [impc, lt_irrefl, ↓reduceIte]
    unfold delta
    norm_num

/-- Bilbiie, Ch 5, p. 12: TANK iMPCs. Savers smooth consumption (`c^S_{t+1} = c^S_t` at
`R = β⁻¹`) subject to `∑ βᵗc^S_t = ∑ βᵗŷ^S_t`, with saver income `(1-λχ)/(1-λ)` at `T` only;
hand-to-mouth consume `χŷ_t`. Then `dc_T/dŷ_T = λχ + (1-λχ)(1-β)β^T` and
`dc_t/dŷ_T = (1-λχ)(1-β)β^T` for `t ≠ T` (for `0 ≤ β < 1`, `λ ≠ 1`). -/
theorem im_tank {β lam χ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl1 : lam ≠ 1) {T : ℕ} {cS : ℕ → ℝ}
    (heu : ∀ t, cS (t + 1) = cS t)
    (hbud : ∑' t : ℕ, β ^ t * cS t =
      ∑' t : ℕ, β ^ t * (if t = T then (1 - lam * χ) / (1 - lam) else 0)) (t : ℕ) :
    cS t = (1 - β) * β ^ T * ((1 - lam * χ) / (1 - lam)) ∧
      lam * (χ * (if t = T then 1 else 0)) + (1 - lam) * cS t =
        if t = T then lam * χ + (1 - lam * χ) * (1 - β) * β ^ T
        else (1 - lam * χ) * (1 - β) * β ^ T := by
  have hc : ∀ t, cS t = cS 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => rw [heu n, ih]
  have hL : ∑' t : ℕ, β ^ t * cS t = cS 0 / (1 - β) := by
    simp only [hc]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]
  have hR : ∑' t : ℕ, β ^ t * (if t = T then (1 - lam * χ) / (1 - lam) else 0) =
      β ^ T * ((1 - lam * χ) / (1 - lam)) := by
    rw [tsum_eq_single T (fun b hb => by simp [hb])]
    simp
  rw [hL, hR, div_eq_iff (by linarith)] at hbud
  have hC : cS t = (1 - β) * β ^ T * ((1 - lam * χ) / (1 - lam)) := by
    rw [hc t, hbud]; ring
  refine ⟨hC, ?_⟩
  have hl : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  rw [hC]
  split_ifs
  · field_simp
  · field_simp
    ring

end Bilbiie.Liquidity
