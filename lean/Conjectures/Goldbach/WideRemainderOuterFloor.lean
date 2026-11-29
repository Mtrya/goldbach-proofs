import Mathlib
import PEqualNP.Outside.L_goldbach_frontier_medcore_model_floor
import PEqualNP.Outside.L_goldbach_skirt_paired_annulus_kernel
import Conjectures.Goldbach.BandTailExtract

open Real Complex intervalIntegral

/-!
# Unconditional signed floor in the far part of the widened remainder

Task `L-goldbach-wide-remainder-outer-floor` (route `wide-arc-signed-remainder`).

## Region identification

With `Q = ⌊log₂(n+2)⌋²`, `Q₁ = ⌊n^{1/3}⌋`, `H = 256·Q₁·Q`:

* `arcs`      : reduced arcs, `q ≤ Q`, radius `Q/(qn)` (the original major arcs);
* `wideArcs`  : `q ≤ Q₁`, radius `H/(qn)`;
* `lowWideArcs`: `q ≤ Q`, radius `H/(qn)`;
* `lowPart = lowWideArcs \ arcs` : the *low-modulus skirt* — proved separately
  (LogTruSoul, PR #2992, via character mean-square + short-interval estimates);
* `remainder = (wideArcs \ arcs) \ lowPart` : the *medium-modulus* part, `Q < q ≤ Q₁`;
* `inner` : the same arcs at the shorter radius `Q·n^{1/6}/(qn)`.

So `remainder \ inner` is the **far part** of the medium-modulus band: annuli
`Q·n^{1/6}/(qn) < |u| ≤ H/(qn)` at moduli `Q < q ≤ Q₁`, minus major-arc contamination.
Set algebra gives the exact form `remainder = wideArcs \ arcs \ lowWideArcs` (proven in
`remainder_eq` below), hence `remainder = ∅` whenever `Q₁ ≤ Q`. That holds for every
`n ≲ 6.2·10⁸` (at `n = 6.1e8`: `Q₁ = 848.9 < Q = 850.9`; at `n = 6.2e8`: `853.7 > 852.2`),
so the medium-modulus regime — for both floors — only starts at `n ≈ 6.2·10⁸`, and the
floor is trivially true below it (`J = 0 ≥ −εn`, proven in `floor_trivial_of_Q1_le_Q`).

## Where the remaining difficulty sits (outer floor)

Expanding `f = S²·E(−nt)` and integrating termwise against the annulus identity, the
signed integral over the far part is `Σ_j G(n+j)·Re I_A(j)` with `G(m) = Σ_{k+l=m} w k w l`
(the weighted Goldbach count, `≈ m·𝔖(m) ≥ 0`) and `I_A(j) = ∫_A E(jt)dt`. The paired
annulus kernel (the whitelist import) gives, exactly, for each annulus
`𝔎(q,a) = {h_q < |u| ≤ H_q}` at `a/q`:

  `∫_{𝔎(q,a)} E(jt)dt = E(j·a/q)·sinc_q(j)`,  `sinc_q(j) = [sin(2πjH_q) − sin(2πjh_q)]/(πj)`,

so summing over `a ⊥ q` produces the Ramanujan sum `c_q(j)·sinc_q(j)`, and
`Φ(j) := Σ_{Q<q≤Q₁} c_q(j)·sinc_q(j)` is the (over-counting) Fourier profile of the
region. Pointwise absolute-value bounds fail badly: `H_q/h_q = 256·n^{1/6}`, so
`L¹_j(sinc_q) ≈ (log n)/3` per modulus and `Σ_j G(n+j)|Φ(j)| ≈ n·(Q₁−Q)·log n ≈ n^{4/3}log n`,
a factor `~n^{1/3}` too large. The negative contribution must cancel **across moduli**
through the Möbius structure `c_q(j) = Σ_{d|(j,q)} d·μ(q/d)`:

* small `|j|` (no self-oscillation): `Φ(j) ≈ (2/n)(H−Q·n^{1/6})·Σ_{Q<q≤Q₁} c_q(j)/q`, and
  `Σ_{Q<q≤Q₁} c_q(j)/q = Σ_{d|j} Σ_{Q/d<q'≤Q₁/d} μ(q')/q'` — Mertens sums of `μ/q`,
  `O(1)` unconditionally by the PNT (available in Mathlib);
* large `|j|`: the phase `2πjH_q = 2πjH/(qn)` rotates with `q`, and partial summation /
  van-der-Corput in `q` gives the cancellation. This is where a character mean-square
  (L²) input over the medium band enters — the same deep input inner-floor needs
  (PR #3931 routes 1/2), so the two floors are expected to share one estimate.

The same two obstructions documented for the inner floor also apply here: per-character
pointwise bounds blow up when a real character mod `q` (with `q ∣ n`) carries a Siegel
zero near `1`; the ways past are (1) a fixed positive-width zero-free strip for Dirichlet
`L`-functions (porting the 7/8 nonvanishing theorem, discussion #3806), or (2) a
character mean-square (L²) bound over the medium band pushed from `q ≤ (log n)²` to
`q ≤ n^{1/3}` — the technique that already worked for the polylog skirt.

This file currently states the frozen goal. The shared circle-method foundation
(orthogonality, expansion, the identity `∫₀¹ f = R(n)`, measurability, the generic
off-diagonal reduction `floor_of_offdiag`) is proved here without `sorry`; the
outer-specific set algebra, the vacuity threshold, and the annulus-kernel bridge are
proved in the `OuterCore` section. The remaining gap is the medium-band signed
cancellation (Mertens small-`j` + oscillatory large-`j`), pinned by the analysis above.
-/

set_option maxHeartbeats 4000000

/-! ### Verified foundations: circle-method orthogonality on [0,1]

These match the frozen statement's `w` and `E` exactly. They are the starting
point of any circle-method proof: the total integral of `f n` over [0,1] is the
weighted Goldbach count `R n = Σ_{k+l=n} w k w l ≥ 0`.
-/

/-- Task's weight: `log` on primes, `0` otherwise (matches the frozen `w`). -/
noncomputable def GW (k : ℕ) : ℝ := if Nat.Prime k then Real.log k else 0

/-- Task's exponential `E x = exp(2πi x)` (matches the frozen `E`). -/
noncomputable def GE (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

lemma GE_add (x y : ℝ) : GE x * GE y = GE (x + y) := by
  simp only [GE]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- ∫₀¹ exp(2πi m t) dt = δ_{m,0} for integer `m`. -/
lemma integral_exp_freq (m : ℤ) :
    (∫ t in (0:ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I) * (m:ℂ) * t))
      = if m = 0 then 1 else 0 := by
  by_cases h : m = 0
  · subst h; simp
  · have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [mul_eq_zero, Real.pi_ne_zero]
    have hc : (2 * Real.pi * Complex.I) * (m:ℂ) ≠ 0 := mul_ne_zero h2pi (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc, if_neg h]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I) * (m:ℂ) * ((1:ℝ):ℂ)) = 1 := by
      have hm := Complex.exp_int_mul_two_pi_mul_I m
      simpa [mul_comm] using hm
    have h0 : Complex.exp ((2 * Real.pi * Complex.I) * (m:ℂ) * ((0:ℝ):ℂ)) = 1 := by simp
    rw [h1, h0]; simp

/-- Bridge: `GE` at an integer multiple of `t` is the standard integer-frequency exponential. -/
lemma GE_int_mul (m : ℤ) (t : ℝ) :
    GE ((m:ℝ) * t) = Complex.exp ((2 * Real.pi * Complex.I) * (m:ℂ) * t) := by
  have h : ((2 * Real.pi * ((m:ℝ) * t) : ℝ) : ℂ) * Complex.I
      = (2 * Real.pi * Complex.I) * (m:ℂ) * t := by
    push_cast
    ring
  simp only [GE, h]

/-- Orthogonality with `GE`: ∫₀¹ GE(m·u) du = δ_{m,0}. -/
lemma integral_GE_freq (m : ℤ) :
    (∫ u in (0:ℝ)..1, GE ((m:ℝ) * u)) = if m = 0 then 1 else 0 := by
  have h : ∀ u : ℝ, GE ((m:ℝ) * u) = Complex.exp ((2 * Real.pi * Complex.I) * (m:ℂ) * u) :=
    fun u => GE_int_mul m u
  simp only [h]
  exact integral_exp_freq m

/-! ### Orthogonality, the circle-method identity, and Goldbach detection -/

lemma nat_cast_sub_eq_zero (a b c : ℕ) :
    (((a:ℤ) + (b:ℤ) - (c:ℤ) : ℤ) = 0) ↔ (a + b = c) := by
  constructor
  · intro h0
    have h1 : ((a:ℤ) + (b:ℤ):ℤ) = (c:ℤ) := by linarith
    have h2 : ((a + b : ℕ):ℤ) = (c:ℤ) := by simpa [Nat.cast_add] using h1
    exact Nat.cast_injective h2
  · intro hc
    have h2 : ((a + b : ℕ):ℤ) = (c:ℤ) := by rw [hc]
    linarith

/-- Orthogonality for a natural frequency combination: the integral picks out `a + b = c`. -/
lemma integral_GE_freq_nat (a b c : ℕ) :
    (∫ u in (0:ℝ)..1, GE (((a:ℝ) + (b:ℝ) - (c:ℝ)) * u))
      = if a + b = c then 1 else 0 := by
  have hrefl : ∀ u : ℝ, GE (((a:ℝ) + (b:ℝ) - (c:ℝ)) * u)
      = Complex.exp ((2 * Real.pi * Complex.I) * (((a:ℤ) + (b:ℤ) - (c:ℤ) : ℤ) : ℂ) * u) := by
    intro u
    rw [show (((a:ℝ) + (b:ℝ) - (c:ℝ)) = (((a:ℤ) + (b:ℤ) - (c:ℤ) : ℤ) : ℝ)) from by
      push_cast; ring]
    exact GE_int_mul ((a:ℤ) + (b:ℤ) - (c:ℤ)) u
  simp only [hrefl]
  rw [integral_exp_freq ((a:ℤ) + (b:ℤ) - (c:ℤ))]
  simp only [nat_cast_sub_eq_zero]

/-- Pointwise: the integrand `S²·E(−nt)` expands into the double sum of
`w k₁ w k₂ · E((k₁+k₂−n)t)` over the square `range(n+1)²`. -/
lemma pointwise_expand (n : ℕ) (t : ℝ) :
    (Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2
      * GE (-(n:ℝ)*t)
      = ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
          ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t) := by
  have hSq : (Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2
           = Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t))
           * Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)) := by
    rw [pow_two]
  rw [hSq, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hE : GE ((i:ℝ)*t) * GE ((j:ℝ)*t) * GE (-(n:ℝ)*t)
          = GE (((i:ℝ) + (j:ℝ) - (n:ℝ)) * t) := by
    rw [GE_add, GE_add]
    congr 1
    push_cast
    ring
  have hring : (↑(GW i) * GE ((i:ℝ)*t)) * (↑(GW j) * GE ((j:ℝ)*t)) * GE (-(n:ℝ)*t)
             = (↑(GW i * GW j) : ℂ) * (GE ((i:ℝ)*t) * GE ((j:ℝ)*t) * GE (-(n:ℝ)*t)) := by
    push_cast
    ring
  rw [hring, hE]

/-! ### The circle-method identity: total integral = weighted Goldbach count -/

lemma continuous_GE : Continuous GE := by
  show Continuous (fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))
  have h1 : Continuous (fun x : ℝ => (2 * Real.pi * x : ℝ)) := continuous_const.mul continuous_id
  have h2 : Continuous (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp h1
  have h3 : Continuous (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) :=
    h2.mul continuous_const
  exact Complex.continuous_exp.comp h3

lemma GW_nonneg (k : ℕ) : 0 ≤ GW k := by
  by_cases h : Nat.Prime k
  · simp only [GW, if_pos h]
    exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · simp [GW, h]

lemma continuous_const_mul_GE (c : ℂ) (r : ℝ) :
    Continuous (fun t => c * GE (r * t)) :=
  continuous_const.mul (continuous_GE.comp (continuous_const.mul continuous_id))

lemma intervalIntegrable_const_mul_GE (c : ℂ) (r : ℝ) :
    IntervalIntegrable (fun t => c * GE (r * t)) MeasureTheory.volume 0 1 :=
  Continuous.intervalIntegrable (continuous_const_mul_GE c r) 0 1

/-- **Circle-method identity.** The total integral over `[0,1]` of the Goldbach integrand
`f n t = (Σ_{k≤n} w k E(k t))² E(-n t)` is exactly the weighted representation count
`Σ_{k≤n} w k · w (n-k)`. This is the seed of the whole route: the analytic object on the
left is a nonnegative count on the right, positive precisely when `n` is a Goldbach number.
(Here `w = GW`, `E = GE`; both are definitionally the frozen statement's `w` and `E`.) -/
lemma integral_f_eq_R (n : ℕ) :
    (∫ t in (0:ℝ)..1,
        (Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2
          * GE (-(n:ℝ)*t))
      = ∑ k ∈ Finset.range (n+1), ((GW k * GW (n - k) : ℝ) : ℂ) := by
  have hexpand : ∀ t : ℝ,
      (Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2 * GE (-(n:ℝ)*t)
      = ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
          ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t) :=
    fun t => pointwise_expand n t
  have hsumint : ∀ k1 : ℕ, IntervalIntegrable (fun t => ∑ k2 ∈ Finset.range (n+1),
        ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t))
      MeasureTheory.volume 0 1 :=
    fun k1 => Continuous.intervalIntegrable
      (continuous_finsetSum (Finset.range (n+1))
        (fun k2 _ => continuous_const_mul_GE _ _)) 0 1
  have houter : (∫ t in (0:ℝ)..1, ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
        ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t))
      = ∑ k1 ∈ Finset.range (n+1), ∫ t in (0:ℝ)..1, ∑ k2 ∈ Finset.range (n+1),
        ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t) :=
    intervalIntegral.integral_finsetSum (fun k1 _ => hsumint k1)
  have hinnerint : ∀ k1 : ℕ, (∫ t in (0:ℝ)..1, ∑ k2 ∈ Finset.range (n+1),
        ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t))
      = ∑ k2 ∈ Finset.range (n+1), ∫ t in (0:ℝ)..1,
        ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t) :=
    fun k1 => intervalIntegral.integral_finsetSum (fun k2 _ => intervalIntegrable_const_mul_GE _ _)
  have hterm : ∀ k1 k2 : ℕ, (∫ t in (0:ℝ)..1,
        ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t))
      = ((GW k1 * GW k2 : ℝ) : ℂ) * (if k1 + k2 = n then (1:ℂ) else 0) := by
    intro k1 k2
    rw [intervalIntegral.integral_const_mul, integral_GE_freq_nat]
  have hcollapse : ∀ k1 ∈ Finset.range (n+1),
      (∑ k2 ∈ Finset.range (n+1), (if k1 + k2 = n then ((GW k1 * GW k2 : ℝ) : ℂ) else (0:ℂ)))
        = ((GW k1 * GW (n - k1) : ℝ) : ℂ) := by
    intro k1 hk1
    have hk1le : k1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)
    rw [Finset.sum_eq_single (n - k1)]
    · rw [if_pos (show k1 + (n - k1) = n by omega)]
    · intro k2 _ hk2
      rw [if_neg (show ¬(k1 + k2 = n) by omega)]
    · intro hk
      rw [Finset.mem_range] at hk
      omega
  simp only [hexpand]
  rw [houter, Finset.sum_congr rfl (fun k1 _ => hinnerint k1),
    Finset.sum_congr rfl (fun k1 _ => Finset.sum_congr rfl (fun k2 _ => hterm k1 k2))]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl (fun k1 hk1 => hcollapse k1 hk1)]

/-- The weighted representation count is nonnegative. -/
lemma R_ge_zero (n : ℕ) : 0 ≤ ∑ k ∈ Finset.range (n+1), (GW k * GW (n - k) : ℝ) :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (GW_nonneg k) (GW_nonneg (n - k)))

/-- **Goldbach detected analytically.** The weighted count is positive iff `n` has a
representation as a sum of two primes (with both summands in `[0, n]`). -/
lemma R_pos_iff (n : ℕ) :
    (0 < ∑ k ∈ Finset.range (n+1), (GW k * GW (n - k) : ℝ))
      ↔ ∃ k ∈ Finset.range (n+1), Nat.Prime k ∧ Nat.Prime (n - k) := by
  constructor
  · intro hpos
    by_contra hnone
    have hterm0 : ∀ k ∈ Finset.range (n+1), (GW k * GW (n - k) : ℝ) = 0 := by
      intro k hk
      by_cases hp : Nat.Prime k
      · by_cases hq : Nat.Prime (n - k)
        · exact absurd ⟨k, hk, hp, hq⟩ hnone
        · simp only [GW, if_neg hq, mul_zero]
      · simp only [GW, if_neg hp, zero_mul]
    rw [Finset.sum_eq_zero hterm0] at hpos
    linarith
  · rintro ⟨k0, hk0, hp, hq⟩
    have hpos_term : 0 < (GW k0 * GW (n - k0) : ℝ) :=
      mul_pos (by simp only [GW, if_pos hp]; exact Real.log_pos (by exact_mod_cast hp.one_lt))
        (by simp only [GW, if_pos hq]; exact Real.log_pos (by exact_mod_cast hq.one_lt))
    exact lt_of_lt_of_le hpos_term
      (Finset.single_le_sum (fun k _ => mul_nonneg (GW_nonneg k) (GW_nonneg (n - k))) hk0)

/-- The real part of the total integral over `[0,1]` is the weighted Goldbach count —
this is exactly `J n Set.univ` for the frozen statement's `J` (via `Set.indicator_univ`). -/
lemma re_total_integral_eq_R (n : ℕ) :
    (intervalIntegral
        (fun t => (Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2
          * GE (-(n:ℝ)*t)) (0:ℝ) 1 MeasureTheory.volume).re
      = ∑ k ∈ Finset.range (n+1), (GW k * GW (n - k) : ℝ) := by
  rw [integral_f_eq_R, Complex.re_sum]
  simp


/-! ### The master reduction: J additivity and the route partition -/

/-- The Goldbach integrand of the frozen statement, built from `GW`/`GE`. -/
noncomputable def fG (n : ℕ) (t : ℝ) : ℂ :=
  (Finset.sum (Finset.range (n+1)) (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2
    * GE (-(n:ℝ)*t)

/-- The frozen `J` functional: real part of the interval integral of the
set-indicator of `A` against the Goldbach integrand. -/
noncomputable def JG (n : ℕ) (A : Set ℝ) : ℝ :=
  (intervalIntegral (fun t => A.indicator (fG n) t) (0:ℝ) 1 MeasureTheory.volume).re

lemma continuous_summand_GE (n : ℕ) (k : ℕ) :
    Continuous (fun t : ℝ => (GW k : ℂ) * GE ((k:ℝ)*t)) :=
  continuous_const_mul_GE _ _

lemma continuous_fG (n : ℕ) : Continuous (fG n) := by
  have hS : Continuous (fun t : ℝ => Finset.sum (Finset.range (n+1))
      (fun k => (GW k : ℂ) * GE ((k:ℝ)*t))) :=
    continuous_finsetSum (Finset.range (n+1)) (fun k _ => continuous_summand_GE n k)
  have h1 : Continuous (fun t : ℝ => (Finset.sum (Finset.range (n+1))
      (fun k => (GW k : ℂ) * GE ((k:ℝ)*t)))^2) := hS.pow 2
  have h2 : Continuous (fun t : ℝ => GE (-(n:ℝ)*t)) :=
    continuous_GE.comp (continuous_const.mul continuous_id)
  exact h1.mul h2

lemma intervalIntegrable_fG (n : ℕ) :
    IntervalIntegrable (fG n) MeasureTheory.volume 0 1 :=
  Continuous.intervalIntegrable (continuous_fG n) 0 1

lemma intervalIntegrable_indicator_fG (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    IntervalIntegrable (fun t => A.indicator (fG n) t) MeasureTheory.volume 0 1 := by
  have hb : (0:ℝ) ≤ 1 := by norm_num
  have hIntOn : MeasureTheory.IntegrableOn (fG n) (Set.Icc (0:ℝ) 1) MeasureTheory.volume :=
    (continuous_fG n).continuousOn.integrableOn_Icc
  have h' : MeasureTheory.IntegrableOn (A.indicator (fG n)) (Set.Icc (0:ℝ) 1)
      MeasureTheory.volume :=
    (show MeasureTheory.Integrable (fG n)
        (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)) from hIntOn).indicator hA
  have h : MeasureTheory.IntegrableOn (A.indicator (fG n)) (Set.uIcc (0:ℝ) 1)
      MeasureTheory.volume := by
    rwa [← Set.uIcc_of_le hb] at h'
  exact h.intervalIntegrable

/-- `JG` is finitely additive over disjoint measurable sets. -/
lemma JG_add (n : ℕ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) : JG n (A ∪ B) = JG n A + JG n B := by
  have hIA := intervalIntegrable_indicator_fG n hA
  have hIB := intervalIntegrable_indicator_fG n hB
  unfold JG
  have hstep : (∫ t in (0:ℝ)..1, (A ∪ B).indicator (fG n) t)
      = (∫ t in (0:ℝ)..1, A.indicator (fG n) t + B.indicator (fG n) t) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact congrFun (Set.indicator_union_of_disjoint hd (fG n)) t
  rw [hstep, intervalIntegral.integral_add hIA hIB, Complex.add_re]

/-! ### Measurability of the arc sets -/

/-- Any "arc family" set — a finite union over coprime `a/q` with `q ≤ Q` of intervals
of a prescribed radius `B q` — is measurable. This covers `arcs`, `wideArcs`,
`lowWideArcs` and `inner` of the frozen statement. -/
lemma measurableSet_arc_family (Q : ℕ) (B : ℕ → ℝ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q
      ∧ |t - (a:ℝ)/(q:ℝ)| ≤ B q} := by
  have hsets : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q
      ∧ |t - (a:ℝ)/(q:ℝ)| ≤ B q}
      = ⋃ q ∈ Finset.range (Q+1), ⋃ a ∈ Finset.range (Q+1),
        {t : ℝ | 1 ≤ q ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a:ℝ)/(q:ℝ)| ≤ B q} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
      exact ⟨q, Finset.mem_range.mpr (Nat.lt_succ_of_le h2), a,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans h3 h2)),
        h1, h3, h4, h5⟩
    · rintro ⟨q, hq, a, ha, h1, h3, h4, h5⟩
      exact ⟨q, a, h1, Nat.le_of_lt_succ (Finset.mem_range.mp hq), h3, h4, h5⟩
  rw [hsets]
  refine Finset.measurableSet_biUnion (Finset.range (Q+1)) (fun q _ =>
    Finset.measurableSet_biUnion (Finset.range (Q+1)) (fun a _ => ?_))
  by_cases h : a ≤ q ∧ Nat.Coprime a q
  · have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hq0
      · subst hq0
        have ha0 : a = 0 := Nat.le_zero.mp h.1
        subst ha0
        exact absurd h.2 (by simp)
      · exact hq0
    have heq : {t : ℝ | 1 ≤ q ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a:ℝ)/(q:ℝ)| ≤ B q}
        = Set.Icc ((a:ℝ)/(q:ℝ) - B q) ((a:ℝ)/(q:ℝ) + B q) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]
      constructor
      · intro hh
        rcases hh with ⟨h1, h2, h3, h4, h5⟩
        constructor <;> linarith
      · intro hh
        rcases hh with ⟨h1, h2⟩
        exact ⟨hq1, h.1, h.2, by linarith, by linarith⟩
    rw [heq]
    exact isClosed_Icc.measurableSet
  · have heq : {t : ℝ | 1 ≤ q ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a:ℝ)/(q:ℝ)| ≤ B q} = ∅ := by
      ext t
      constructor
      · intro hmem
        exact h ⟨hmem.2.1, hmem.2.2.1⟩
      · intro hfalse
        exact False.elim hfalse
    rw [heq]
    exact MeasurableSet.empty

/-! ### The frozen regions and the route partition -/

noncomputable def Qf (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2
noncomputable def Q1f (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
noncomputable def Hf (n : ℕ) : ℕ := 256 * Q1f n * Qf n

noncomputable def arcsRegion (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Qf n ∧ a ≤ q ∧ Nat.Coprime a q
    ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Qf n:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def wideArcsRegion (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q1f n ∧ a ≤ q ∧ Nat.Coprime a q
    ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def lowWideArcsRegion (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Qf n ∧ a ≤ q ∧ Nat.Coprime a q
    ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def innerRegion (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q1f n ∧ a ≤ q ∧ Nat.Coprime a q
    ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def lowPartRegion (n : ℕ) : Set ℝ := lowWideArcsRegion n \ arcsRegion n

noncomputable def remainderRegion (n : ℕ) : Set ℝ :=
  (wideArcsRegion n \ arcsRegion n) \ lowPartRegion n

lemma measurableSet_arcsRegion (n : ℕ) : MeasurableSet (arcsRegion n) :=
  measurableSet_arc_family (Qf n) (fun q => (Qf n:ℝ)/((q:ℝ)*(n:ℝ)))

lemma measurableSet_wideArcsRegion (n : ℕ) : MeasurableSet (wideArcsRegion n) :=
  measurableSet_arc_family (Q1f n) (fun q => (Hf n:ℝ)/((q:ℝ)*(n:ℝ)))

lemma measurableSet_lowWideArcsRegion (n : ℕ) : MeasurableSet (lowWideArcsRegion n) :=
  measurableSet_arc_family (Qf n) (fun q => (Hf n:ℝ)/((q:ℝ)*(n:ℝ)))

lemma measurableSet_innerRegion (n : ℕ) : MeasurableSet (innerRegion n) :=
  measurableSet_arc_family (Q1f n) (fun q => (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))

lemma measurableSet_lowPartRegion (n : ℕ) : MeasurableSet (lowPartRegion n) :=
  (measurableSet_lowWideArcsRegion n).diff (measurableSet_arcsRegion n)

lemma measurableSet_remainderRegion (n : ℕ) : MeasurableSet (remainderRegion n) :=
  ((measurableSet_wideArcsRegion n).diff (measurableSet_arcsRegion n)).diff
    (measurableSet_lowPartRegion n)

/-! ### The wide-arc window is far below `n` -/

/-- For `L ≥ 63` the binomial tail of `(L+1)^6` is absorbed by one extra factor `L^6`. -/
private lemma pow_six_succ_le_two_mul (L : ℕ) (hL : 63 ≤ L) : (L + 1)^6 ≤ 2 * L^6 := by
  have h1 : 1 ≤ L := by omega
  have hpow5 : ∀ k : ℕ, k ≤ 5 → L^k ≤ L^5 := fun k hk => pow_le_pow_right' h1 hk
  have htail : 6*L^5 + 15*L^4 + 20*L^3 + 15*L^2 + 6*L + 1 ≤ 63 * L^5 := by
    have e5 : 15 * L^4 ≤ 15 * L^5 :=
      mul_le_mul_of_nonneg_left (hpow5 4 (by omega)) (Nat.zero_le _)
    have e4 : 20 * L^3 ≤ 20 * L^5 :=
      mul_le_mul_of_nonneg_left (hpow5 3 (by omega)) (Nat.zero_le _)
    have e3 : 15 * L^2 ≤ 15 * L^5 :=
      mul_le_mul_of_nonneg_left (hpow5 2 (by omega)) (Nat.zero_le _)
    have h15 : L ≤ L^5 := by simpa only [Nat.pow_one] using hpow5 1 (by omega)
    have e2 : 6 * L ≤ 6 * L^5 := mul_le_mul_of_nonneg_left h15 (Nat.zero_le _)
    have e1 : (1:ℕ) ≤ L^5 := hpow5 0 (by omega)
    omega
  have hL6 : L * L^5 = L^6 := calc
    L * L^5 = L^1 * L^5 := by rw [Nat.pow_one]
    _ = L^(1+5) := (Nat.pow_add L 1 5).symm
    _ = L^6 := by norm_num
  calc (L+1)^6 = L^6 + (6*L^5 + 15*L^4 + 20*L^3 + 15*L^2 + 6*L + 1) := by ring
    _ ≤ L^6 + 63 * L^5 := Nat.add_le_add_left htail _
    _ ≤ L^6 + L * L^5 :=
        Nat.add_le_add_left (mul_le_mul_of_nonneg_right hL (Nat.zero_le _)) _
    _ = L^6 + L^6 := by rw [hL6]
    _ = 2 * L^6 := by ring

/-- Induction engine: `(63+k)^6 · 2^25 < 2^(63+k)`, i.e. `L^6 < 2^(L-25)` for `L ≥ 63`. -/
private lemma pow_six_mul_two25_lt (k : ℕ) : (63 + k)^6 * 2^25 < 2^(63 + k) := by
  induction k with
  | zero =>
    have h : 63^6 < 2^38 := by norm_num
    calc 63^6 * 2^25 < 2^38 * 2^25 := mul_lt_mul_of_pos_right h (by norm_num)
      _ = 2^(38+25) := (Nat.pow_add 2 38 25).symm
      _ = 2^63 := by norm_num
  | succ k ih =>
    have heq : 63 + (k+1) = 63 + k + 1 := by omega
    rw [heq]
    have h1 := pow_six_succ_le_two_mul (63+k) (by omega)
    calc (63+k+1)^6 * 2^25 ≤ 2 * (63+k)^6 * 2^25 :=
        mul_le_mul_of_nonneg_right h1 (Nat.zero_le _)
      _ = (63+k)^6 * 2^25 * 2 := by ring
      _ < 2^(63+k) * 2 := mul_lt_mul_of_pos_right ih (by norm_num)
      _ = 2^(63+k+1) := by rw [Nat.pow_succ]

/-- **The window is far below `n`.** For `n ≥ 2^63`,
`Hf n = 256·⌊n^{1/3}⌋·(log₂(n+2))² < n`. In particular every wide arc
`|t - a/q| ≤ Hf n/(qn)` with `q ≤ Q1f n` lies inside `(0,1)`. -/
lemma Hf_lt_n (n : ℕ) (hn : 2^63 ≤ n) : Hf n < n := by
  have hpos : 0 < n + 2 := by omega
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = Nat.log 2 (n + 2) := ⟨Nat.log 2 (n + 2), rfl⟩
  have hL63 : 63 ≤ L := by
    by_contra hcon
    push_neg at hcon
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n+2)
    rw [← hLdef] at hlt
    simp only [Nat.succ_eq_add_one] at hlt
    have h2 : 2^(L+1) ≤ 2^63 := pow_le_pow_right' (a := 2) (by norm_num) (by omega)
    omega
  have h2L : 2^L ≤ n + 2 := by
    rw [hLdef]
    exact Nat.pow_log_le_self 2 (by omega)
  have hp2 : 2^(L-1) ≤ n := by
    have hL1 : 2^L = 2^(L-1) * 2 := by
      rw [← Nat.pow_succ 2 (L-1)]
      exact congrArg (2 ^ ·) (show L = (L-1) + 1 from by omega)
    omega
  have hk := pow_six_mul_two25_lt (L - 63)
  have hLL : 63 + (L - 63) = L := by omega
  have hk2 : L^6 * 2^25 < 2^L := hLL ▸ hk
  have hkey : L^6 * 2^24 < n := by
    have h1 : L^6 * 2^25 = 2 * (L^6 * 2^24) := by ring
    have h2 : 2^L ≤ 2 * n := by omega
    have h3 : 2 * (L^6 * 2^24) < 2^L := by rw [← h1]; exact hk2
    exact lt_of_mul_lt_mul_left (h3.trans_le h2) (Nat.zero_le _)
  have hn1 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hposn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h16L : (16:ℝ) * L < (n:ℝ)^(1/6:ℝ) := by
    by_contra hcon
    push_neg at hcon
    have hpow : ((n:ℝ)^(1/6:ℝ))^((6:ℕ):ℝ) = (n:ℝ) := by
      rw [← Real.rpow_mul hn1]
      have he : (1/6:ℝ) * ((6:ℕ):ℝ) = 1 := by norm_num
      rw [he, Real.rpow_one]
    have hle : ((n:ℝ)^(1/6:ℝ))^((6:ℕ):ℝ) ≤ ((16:ℝ)*L)^((6:ℕ):ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hn1 (1/6:ℝ)) hcon (by norm_num)
    have h16 : ((16:ℝ)*L)^((6:ℕ):ℝ) < (n:ℝ) := by
      have e1 : ((16:ℝ)*L)^((6:ℕ):ℝ) = ((16:ℝ)*L)^(6:ℕ) := Real.rpow_natCast _ 6
      have e2 : ((16:ℝ)*L)^(6:ℕ) = (16:ℝ)^(6:ℕ) * (L:ℝ)^(6:ℕ) := mul_pow _ _ 6
      have e3 : (L:ℝ)^(6:ℕ) = ((L^6:ℕ):ℝ) := by norm_cast
      have e4 : (16:ℝ)^(6:ℕ) = ((16^6:ℕ):ℝ) := by norm_cast
      have e5 : ((16^6:ℕ):ℝ) = ((2^24:ℕ):ℝ) := by norm_num
      rw [e1, e2, e4, e5, e3, ← Nat.cast_mul, mul_comm]
      exact Nat.cast_lt.mpr hkey
    rw [hpow] at hle
    linarith
  have hsquare : ((16:ℝ)*L)^((2:ℕ):ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have h1 := Real.rpow_lt_rpow (show 0 ≤ (16:ℝ)*L from by positivity) h16L
      (show 0 < ((2:ℕ):ℝ) from by norm_num)
    have h2 : ((n:ℝ)^(1/6:ℝ))^((2:ℕ):ℝ) = (n:ℝ)^(1/3:ℝ) := by
      rw [← Real.rpow_mul hn1]
      have he : (1/6:ℝ) * ((2:ℕ):ℝ) = 1/3 := by norm_num
      rw [he]
    rw [h2] at h1
    exact h1
  have hone : (1:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have h1n : (1:ℕ) < n := by omega
    have h2 := Real.rpow_lt_rpow (show (0:ℝ) ≤ 1 from by norm_num)
      (show (1:ℝ) < (n:ℝ) from by exact_mod_cast h1n) (show 0 < (1/3:ℝ) from by norm_num)
    rwa [Real.one_rpow] at h2
  have htwo3 : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) < (n:ℝ) := by
    have he1 : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(2/3:ℝ) := by
      rw [← Real.rpow_add hposn]
      have he : (1/3:ℝ) + (1/3:ℝ) = 2/3 := by ring
      rw [he]
    have he2 : (n:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by
      rw [← Real.rpow_add hposn]
      have he : (1/3:ℝ) + (2/3:ℝ) = 1 := by ring
      rw [he, Real.rpow_one]
    calc (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(2/3:ℝ) := he1
      _ < (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by
          have h := mul_lt_mul_of_pos_right hone (Real.rpow_pos_of_pos hposn (2/3:ℝ))
          rwa [one_mul] at h
      _ = (n:ℝ) := he2.symm
  have hQ1 : (Q1f n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (Real.rpow_nonneg hn1 (1/3:ℝ))
  have hHf : (Hf n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) * ((16:ℝ)*L)^((2:ℕ):ℝ) := by
    have h1 : (Hf n : ℝ) = 256 * (Q1f n : ℝ) * (Qf n : ℝ) := by
      simp only [Hf]; norm_cast
    rw [h1]
    have hQf : (Qf n : ℝ) = (L:ℝ)^(2:ℕ) := by simp only [Qf, ← hLdef]; norm_cast
    rw [hQf]
    have hq : (256:ℝ) * (Q1f n:ℝ) ≤ (256:ℝ) * (n:ℝ)^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_left hQ1 (by norm_num)
    have hex : (256:ℝ) * (n:ℝ)^(1/3:ℝ) * (L:ℝ)^(2:ℕ)
        = (n:ℝ)^(1/3:ℝ) * ((16:ℝ)*L)^((2:ℕ):ℝ) := by
      rw [Real.rpow_natCast, mul_pow]; ring
    rw [← hex]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg (L:ℝ))
  have hreal : (Hf n : ℝ) < (n:ℝ) :=
    calc (Hf n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) * ((16:ℝ)*L)^((2:ℕ):ℝ) := hHf
      _ < (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) :=
          mul_lt_mul_of_pos_left hsquare (Real.rpow_pos_of_pos hposn (1/3:ℝ))
      _ < (n:ℝ) := htwo3
  exact Nat.cast_lt.mp hreal

/-- The remainder region lives inside `(0,1)`: its arcs have `Qf n < q ≤ Q1f n`, so the
Farey point `a/q` lies in `[1/q, 1-1/q]` while the radius `Hf n/(qn) < 1/q` by `Hf_lt_n`. -/
lemma remainderRegion_subset_Icc (n : ℕ) (hn : 2^63 ≤ n) :
    remainderRegion n ⊆ Set.Icc (0:ℝ) 1 := by
  have hf : Hf n < n := Hf_lt_n n hn
  have hQ1 : 1 ≤ Qf n := by
    have hl : 1 ≤ Nat.log 2 (n + 2) :=
      Nat.succ_le_of_lt (Nat.log_pos (by norm_num : 1 < 2) (by have := hn; omega))
    show 1 ≤ (Nat.log 2 (n + 2)) ^ 2
    nlinarith
  intro t ht
  have hwa : t ∈ wideArcsRegion n := ht.1.1
  have hna : t ∉ arcsRegion n := ht.1.2
  have hnl : t ∉ lowWideArcsRegion n := fun hcon => ht.2 ⟨hcon, hna⟩
  obtain ⟨q, a, hq1, hqQ1, haq, hcop, hdist⟩ := hwa
  have hqQf : Qf n < q := by
    by_contra hcon
    exact hnl ⟨q, a, hq1, le_of_not_gt hcon, haq, hcop, hdist⟩
  have h1q : 1 < q := lt_of_le_of_lt hQ1 hqQf
  have hane0 : a ≠ 0 := by
    intro h0
    rw [h0] at hcop
    have hq1' := (Nat.coprime_zero_left q).mp hcop
    omega
  have hlt : a < q := by
    rcases Nat.lt_or_ge a q with h | h
    · exact h
    · have heq : a = q := le_antisymm haq h
      rw [heq] at hcop
      have hq1' := (Nat.coprime_self q).mp hcop
      omega
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero hane0
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hq0
  have hrad : (Hf n:ℝ) / ((q:ℝ)*(n:ℝ)) < 1/(q:ℝ) := by
    rw [div_lt_iff₀ (mul_pos hq0 hn0)]
    field_simp
    exact_mod_cast hf
  have ha1r : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha1
  have hage : (1:ℝ)/(q:ℝ) ≤ (a:ℝ)/(q:ℝ) := (div_le_div_iff_of_pos_right hq0).mpr ha1r
  have hale : (a:ℝ)/(q:ℝ) + 1/(q:ℝ) ≤ 1 := by
    have h1 : ((a:ℝ) + 1)/(q:ℝ) ≤ 1 := by
      rw [div_le_one hq0]
      exact_mod_cast (show a + 1 ≤ q from by omega)
    rwa [add_div] at h1
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdist
  have ht0 : 0 < t := by
    have hq0r : 0 < 1/(q:ℝ) := div_pos one_pos hq0
    linarith
  have ht1 : t < 1 := by linarith
  exact ⟨le_of_lt ht0, ht1.le⟩

/-- **The route partition.** The weighted Goldbach count `JG n univ` splits exactly into
the five route pieces: major arcs, low-modulus skirt, the target band
(`remainder ∩ inner`), the outer skirt (`remainder \ inner`) and the deep minor arcs.
Hence the target band equals the count minus the other four — the master checklist of
the `wide-arc-signed-remainder` route. The containments `arcs ⊆ wideArcs`,
`lowWideArcs ⊆ wideArcs`, `inner ⊆ wideArcs` hold asymptotically (`Q ≤ Q₁`, `Q ≤ H`,
`Q·n^{1/6} ≤ H`). -/
lemma JG_partition (n : ℕ)
    (hsub1 : arcsRegion n ⊆ wideArcsRegion n)
    (hsub2 : lowWideArcsRegion n ⊆ wideArcsRegion n)
    (hsub3 : innerRegion n ⊆ wideArcsRegion n) :
    JG n (remainderRegion n ∩ innerRegion n)
      = JG n Set.univ - JG n (arcsRegion n) - JG n (lowPartRegion n)
        - JG n (remainderRegion n \ innerRegion n)
        - JG n (Set.univ \ wideArcsRegion n) := by
  have hUW : MeasurableSet (Set.univ \ wideArcsRegion n) :=
    MeasurableSet.univ.diff (measurableSet_wideArcsRegion n)
  have hWAdiff : MeasurableSet (wideArcsRegion n \ arcsRegion n) :=
    (measurableSet_wideArcsRegion n).diff (measurableSet_arcsRegion n)
  have h1 : JG n Set.univ = JG n (wideArcsRegion n) + JG n (Set.univ \ wideArcsRegion n) := by
    have hdisj : Disjoint (wideArcsRegion n) (Set.univ \ wideArcsRegion n) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext t
      simp
    have hthis := JG_add n (measurableSet_wideArcsRegion n) hUW hdisj
    rw [← Set.compl_eq_univ_diff, Set.union_compl_self, Set.compl_eq_univ_diff] at hthis
    exact hthis
  have h2 : JG n (wideArcsRegion n)
      = JG n (arcsRegion n) + JG n (wideArcsRegion n \ arcsRegion n) := by
    have hdisj : Disjoint (arcsRegion n) (wideArcsRegion n \ arcsRegion n) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext t
      simp
    have hthis := JG_add n (measurableSet_arcsRegion n) hWAdiff hdisj
    rw [Set.union_diff_self, Set.union_eq_self_of_subset_left hsub1] at hthis
    exact hthis
  have h3 : JG n (wideArcsRegion n \ arcsRegion n)
      = JG n (lowPartRegion n) + JG n (remainderRegion n) := by
    have hseteq : wideArcsRegion n \ arcsRegion n
        = lowPartRegion n ∪ remainderRegion n := by
      ext t
      simp only [lowPartRegion, remainderRegion, Set.mem_sdiff, Set.mem_union]
      by_cases h1t : t ∈ arcsRegion n
      · simp [h1t]
      · by_cases h2t : t ∈ lowWideArcsRegion n
        · simp [h1t, h2t, hsub2 h2t]
        · simp [h1t, h2t]
    have hdisj : Disjoint (lowPartRegion n) (remainderRegion n) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext t
      simp [lowPartRegion, remainderRegion]
    rw [hseteq]
    exact JG_add n (measurableSet_lowPartRegion n) (measurableSet_remainderRegion n) hdisj
  have h4 : JG n (remainderRegion n)
      = JG n (remainderRegion n ∩ innerRegion n)
        + JG n (remainderRegion n \ innerRegion n) := by
    have hseteq : remainderRegion n
        = remainderRegion n ∩ innerRegion n ∪ (remainderRegion n \ innerRegion n) := by
      ext t
      simp only [remainderRegion, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
      tauto
    have hdisj : Disjoint (remainderRegion n ∩ innerRegion n)
        (remainderRegion n \ innerRegion n) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext t
      simp [remainderRegion]
    nth_rewrite 1 [hseteq]
    exact JG_add n
      ((measurableSet_remainderRegion n).inter (measurableSet_innerRegion n))
      ((measurableSet_remainderRegion n).diff (measurableSet_innerRegion n)) hdisj
  rw [h4] at h3
  rw [h3] at h2
  rw [h2] at h1
  linarith

/-- **Route checklist.** The frozen floor for the target band follows from the four
route bounds: the major arcs capture the weighted count up to `εn/2`, and each of
the low skirt, the outer skirt and the deep minor arcs contributes at most `εn/6`.
Every route sub-task supplies exactly one of these hypotheses. -/
theorem JG_target_floor (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsub1 : arcsRegion n ⊆ wideArcsRegion n)
    (hsub2 : lowWideArcsRegion n ⊆ wideArcsRegion n)
    (hsub3 : innerRegion n ⊆ wideArcsRegion n)
    (harcs : JG n (arcsRegion n) ≤ JG n Set.univ + ε / 2 * n)
    (hlow : JG n (lowPartRegion n) ≤ ε / 6 * n)
    (houter : JG n (remainderRegion n \ innerRegion n) ≤ ε / 6 * n)
    (hdeep : JG n (Set.univ \ wideArcsRegion n) ≤ ε / 6 * n) :
    -(ε * n) ≤ JG n (remainderRegion n ∩ innerRegion n) := by
  have hpart := JG_partition n hsub1 hsub2 hsub3
  linarith

/-!
### Off-diagonal reduction

The band integral splits into the nonnegative diagonal term `R(n) · K(0)` — where
`K(0) = Re ∫_B 1 ≥ 0` — plus an explicit off-diagonal signed series with real weights
`GW k1 * GW k2` and oscillatory factors `Re ∫_B E((k1+k2−n)t)`. The floor `−εn ≤ JG n B`
therefore reduces to a lower bound on that discrete series.
-/
section OffDiag
open scoped Classical

lemma GE_zero : GE 0 = 1 := by
  show Complex.exp ((2 * Real.pi * 0 : ℝ) * Complex.I) = 1
  have h0 : ((2 * Real.pi * 0 : ℝ) : ℂ) = 0 := by norm_num
  rw [h0, zero_mul, Complex.exp_zero]

/-- Integrability of the indicator of a measurable set against a continuous function. -/
lemma intervalIntegrable_indicator_continuous {g : ℝ → ℂ} (hg : Continuous g)
    {B : Set ℝ} (hB : MeasurableSet B) :
    IntervalIntegrable (fun t => B.indicator g t) MeasureTheory.volume (0:ℝ) 1 := by
  have hb : (0:ℝ) ≤ 1 := by norm_num
  have hIntOn : MeasureTheory.IntegrableOn g (Set.Icc (0:ℝ) 1) MeasureTheory.volume :=
    hg.continuousOn.integrableOn_Icc
  have h' : MeasureTheory.IntegrableOn (B.indicator g) (Set.Icc (0:ℝ) 1)
      MeasureTheory.volume :=
    (show MeasureTheory.Integrable g
        (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)) from hIntOn).indicator hB
  have h : MeasureTheory.IntegrableOn (B.indicator g) (Set.uIcc (0:ℝ) 1)
      MeasureTheory.volume := by
    rwa [← Set.uIcc_of_le hb] at h'
  exact h.intervalIntegrable

/-- Pointwise-form finite-sum integrability. -/
lemma intervalIntegrable_sum_pointwise {ι : Type*} {F : ι → ℝ → ℂ} (s : Finset ι)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume (0:ℝ) 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, F i t) MeasureTheory.volume (0:ℝ) 1 := by
  exact (IntervalIntegrable.sum s hF).congr (fun t _ => by rw [Finset.sum_apply])

/-- Finite-sum interchange for interval integrals. -/
lemma intervalIntegral_sum {ι : Type*} (F : ι → ℝ → ℂ) (s : Finset ι)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ s, F i t)
      = ∑ i ∈ s, (∫ t in (0:ℝ)..1, F i t) := by
  classical
  revert hF
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert i s hi ih =>
    intro hF
    have hFi : IntervalIntegrable (F i) MeasureTheory.volume (0:ℝ) 1 :=
      hF i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, IntervalIntegrable (F j) MeasureTheory.volume (0:ℝ) 1 :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun t => ∑ j ∈ s, F j t) MeasureTheory.volume (0:ℝ) 1 :=
      intervalIntegrable_sum_pointwise s hs
    have hcongr : Set.EqOn (fun t => ∑ j ∈ insert i s, F j t)
        (fun t => F i t + ∑ j ∈ s, F j t) (Set.uIcc (0:ℝ) 1) := fun t _ => by
      show ∑ j ∈ insert i s, F j t = F i t + ∑ j ∈ s, F j t
      rw [Finset.sum_insert hi]
    calc (∫ t in (0:ℝ)..1, ∑ j ∈ insert i s, F j t)
        = ∫ t in (0:ℝ)..1, (F i t + ∑ j ∈ s, F j t) :=
          intervalIntegral.integral_congr hcongr
      _ = (∫ t in (0:ℝ)..1, F i t) + (∫ t in (0:ℝ)..1, ∑ j ∈ s, F j t) :=
          intervalIntegral.integral_add hFi hsum
      _ = ∑ j ∈ insert i s, (∫ t in (0:ℝ)..1, F j t) := by
          rw [Finset.sum_insert hi, ← ih hs]

/-- Pulling a complex scalar out of a band integral. -/
theorem integral_indicator_smul (c : ℂ) (g : ℝ → ℂ) (r : ℝ) (hcg : Continuous g)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (intervalIntegral (fun t => B.indicator (fun t => c * g (r * t)) t) (0:ℝ) 1
        MeasureTheory.volume)
      = c * (intervalIntegral (fun t => B.indicator (fun t => g (r * t)) t) (0:ℝ) 1
        MeasureTheory.volume) := by
  rw [intervalIntegral.integral_congr
    (f := fun t => B.indicator (fun t => c * g (r * t)) t)
    (g := fun t => c * B.indicator (fun t => g (r * t)) t)
    (by intro t _; by_cases ht : t ∈ B <;> simp [ht])]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact MeasureTheory.integral_const_mul c _

/-- The diagonal term `K(0) = Re ∫_B 1` is nonnegative. -/
theorem K_zero_nonneg {B : Set ℝ} (hB : MeasurableSet B) :
    0 ≤ (intervalIntegral (fun t => B.indicator (fun _ => GE 0) t) (0:ℝ) 1
      MeasureTheory.volume).re := by
  have hcongr : Set.EqOn (fun t => B.indicator (fun _ => GE 0) t)
      (fun t => ((B.indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ)) (Set.uIcc (0:ℝ) 1) := by
    intro t _
    by_cases ht : t ∈ B
    · simp [ht, GE_zero]
    · simp [ht]
  rw [intervalIntegral.integral_congr
    (f := fun t => B.indicator (fun _ => GE 0) t)
    (g := fun t => ((B.indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ)) hcongr,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_complex_ofReal, Complex.ofReal_re]
  exact MeasureTheory.integral_nonneg (fun t => by by_cases ht : t ∈ B <;> simp [ht])

/-- On a diagonal pair the oscillatory factor is `K(0)`. -/
theorem K_diag (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) {k1 k2 : ℕ} (hn : k1 + k2 = n) :
    (intervalIntegral
      (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t) (0:ℝ) 1
        MeasureTheory.volume)
      = intervalIntegral (fun t => B.indicator (fun _ => GE 0) t) (0:ℝ) 1
        MeasureTheory.volume := by
  have h0 : ((k1:ℝ) + (k2:ℝ) - (n:ℝ)) = 0 := by
    have hcast : ((k1:ℝ) + (k2:ℝ)) = (n:ℝ) := by rw [← Nat.cast_add, hn]
    rw [hcast, sub_self]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [h0, zero_mul]

/-- **Off-diagonal expansion.** The band integral expands into the double sum with the
real weights `GW k1 * GW k2` outside the real part of each oscillatory band integral. -/
theorem JG_offdiag_expand (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    JG n B = ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
        (GW k1 * GW k2 : ℝ) * (intervalIntegral
          (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
            (0:ℝ) 1 MeasureTheory.volume).re := by
  have hmain : (intervalIntegral (fun t => B.indicator (fG n) t) (0:ℝ) 1 MeasureTheory.volume)
      = ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
          ((GW k1 * GW k2 : ℝ) : ℂ) * (intervalIntegral
            (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
              (0:ℝ) 1 MeasureTheory.volume) := by
    have hint : Set.EqOn (B.indicator (fG n))
        (fun t => ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
          B.indicator (fun t => ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
        (Set.uIcc (0:ℝ) 1) := by
      intro t _
      show B.indicator (fG n) t = ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
        B.indicator (fun t => ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t
      by_cases ht : t ∈ B
      · rw [Set.indicator_apply (B) (fG n) t, if_pos ht]
        simp only [fG]
        rw [pointwise_expand n t]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
        rw [Set.indicator_apply, if_pos ht]
      · rw [Set.indicator_apply (B) (fG n) t, if_neg ht]
        refine Eq.symm (Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 _ => ?_)
        rw [Set.indicator_apply, if_neg ht]
    rw [intervalIntegral.integral_congr hint]
    rw [intervalIntegral_sum
      (fun k1 t => ∑ k2 ∈ Finset.range (n+1),
        B.indicator (fun t => ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
      (Finset.range (n+1))
      (fun k1 _ => intervalIntegrable_sum_pointwise (Finset.range (n+1))
        (fun k2 _ => intervalIntegrable_indicator_continuous
          (continuous_const_mul_GE _ _) hB))]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [intervalIntegral_sum
      (fun k2 t => B.indicator
        (fun t => ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
      (Finset.range (n+1))
      (fun k2 _ => intervalIntegrable_indicator_continuous
        (continuous_const_mul_GE _ _) hB)]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    exact integral_indicator_smul ((GW k1 * GW k2 : ℝ) : ℂ) GE ((k1:ℝ) + (k2:ℝ) - (n:ℝ))
      continuous_GE hB
  unfold JG
  rw [hmain, Complex.re_sum]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Floor from the off-diagonal bound.** The diagonal contribution is nonnegative
(`R(n) · K(0) ≥ 0`), so the floor `−εn ≤ JG n B` holds as soon as the off-diagonal
signed series (diagonal pairs zeroed out) is bounded below by `−εn`. -/
theorem floor_of_offdiag (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε)
    (hoff : -ε * n ≤ ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
        (if k1 + k2 = n then 0 else (GW k1 * GW k2 : ℝ)) *
          (intervalIntegral
            (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
              (0:ℝ) 1 MeasureTheory.volume).re) :
    -ε * n ≤ JG n B := by
  have hge : ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
      (if k1 + k2 = n then 0 else (GW k1 * GW k2 : ℝ)) *
        (intervalIntegral
          (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
            (0:ℝ) 1 MeasureTheory.volume).re
      ≤ JG n B := by
    rw [JG_offdiag_expand n hB]
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
    by_cases h : k1 + k2 = n
    · rw [if_pos h, K_diag n hB h, zero_mul]
      exact mul_nonneg (mul_nonneg (GW_nonneg k1) (GW_nonneg k2)) (K_zero_nonneg hB)
    · rw [if_neg h]
  linarith

end OffDiag

/-!
### Route 2: character mean-square dilution

The engine for the "character mean-square (L²) → pointwise transfer" route over the
medium-modulus band: summing `‖∑_χ c_χ χ(a)‖²` over all residue classes `a mod q`
dilutes a single exceptional character by a factor `φ(q)` (Dirichlet character
orthogonality). Together with the signed-pair coefficient bound
`‖τ(χ⁻¹)τ(ψ⁻¹)G_q(χψ,−n)/φ(q)²‖ ≤ √(dχ dψ)/φ(q)` this isolates the remaining
large-sieve / zero-free-strip input as an explicit hypothesis.
-/
section Route2
open scoped ComplexConjugate
open scoped Classical
open Finset MulChar

/-- `(‖z‖ : ℂ)² = z * conj z` unfolds to the real norm square via `re`. -/
theorem norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  have h1 : ‖z‖ ^ 2 = (z.re * z.re + z.im * z.im : ℝ) := RCLike.norm_sq_eq_def_ax z
  rw [h1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- A Dirichlet character value at `a` conjugates to the inverse character at `a`. -/
theorem conj_char_apply_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    conj (χ a) = χ⁻¹ a := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have h1 : ‖χ a‖ = 1 := by
      rw [← ha.unit_spec]
      exact χ.unit_norm_eq_one ha.unit
    have hnz : χ a ≠ 0 := by
      intro hc
      rw [hc] at h1
      simp at h1
    have hz : (χ a) * conj (χ a) = (χ a) * (χ a)⁻¹ := by
      rw [RCLike.mul_conj, h1]
      norm_num
      rw [mul_inv_cancel₀ hnz]
    exact mul_left_cancel₀ hnz hz
  · rw [MulCharClass.map_nonunit χ ha, inv_zero, map_zero (starRingEnd ℂ)]

/-- `re (z * k) = re z * k` for a natural scalar. -/
theorem re_mul_natCast' (z : ℂ) (k : ℕ) : (z * (k : ℂ)).re = z.re * k := by
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]

/-- **Character mean-square dilution.** For coefficients `c : DirichletCharacter ℂ q → ℂ`,
`∑_a ‖∑_χ c_χ χ(a)‖² = φ(q) · ∑_χ ‖c_χ‖²`. A single exceptional character carries a
`1/φ(q)` fraction of the total arc mass — the dilution mechanism of the L² route. -/
theorem char_L2_dilution (q : ℕ) [NeZero q] (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a : ZMod q, ‖∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2
      = (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by
  have hexp : ∀ a : ZMod q, (∑ χ : DirichletCharacter ℂ q, c χ * χ a)
      * conj (∑ ψ : DirichletCharacter ℂ q, c ψ * ψ a)
      = ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
          c χ * conj (c ψ) * ((χ * ψ⁻¹) a) := by
    intro a
    rw [map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
    rw [map_mul (starRingEnd ℂ), conj_char_apply_eq_inv, MulChar.mul_apply]
    ring
  have hinner : ∀ χ ψ : DirichletCharacter ℂ q,
      ∑ a : ZMod q, (χ * ψ⁻¹) a = if χ = ψ then ((q.totient : ℂ)) else 0 := by
    intro χ ψ
    by_cases h : χ = ψ
    · subst h
      rw [if_pos rfl, mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · rw [if_neg h, MulChar.sum_eq_zero_of_ne_one]
      intro h1
      exact h (mul_inv_eq_one.mp h1)
  have hswap : ∑ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
      c χ * conj (c ψ) * ((χ * ψ⁻¹) a)
      = ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q, ∑ a : ZMod q,
          c χ * conj (c ψ) * ((χ * ψ⁻¹) a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun χ _ => Finset.sum_comm
  have hif : ∀ χ ψ : DirichletCharacter ℂ q,
      c χ * conj (c ψ) * (if χ = ψ then ((q.totient : ℂ)) else 0)
        = if χ = ψ then c χ * conj (c ψ) * ((q.totient : ℂ)) else 0 := by
    intro χ ψ
    by_cases h : χ = ψ <;> simp [h]
  -- main computation
  rw [Finset.sum_congr rfl fun a _ => norm_sq_eq_re_mul_conj (∑ χ : DirichletCharacter ℂ q, c χ * χ a)]
  rw [← Complex.re_sum]
  have hbig : ∑ a : ZMod q, (∑ χ : DirichletCharacter ℂ q, c χ * χ a)
      * conj (∑ ψ : DirichletCharacter ℂ q, c ψ * ψ a)
      = ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q, ∑ a : ZMod q,
          c χ * conj (c ψ) * ((χ * ψ⁻¹) a) := by
    rw [Finset.sum_congr rfl fun a _ => hexp a]
    exact hswap
  rw [hbig]
  rw [Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => by
    rw [← Finset.mul_sum, hinner χ ψ, hif χ ψ]]
  rw [Finset.sum_congr rfl fun χ _ => Finset.sum_ite_eq Finset.univ χ
    (fun ψ => c χ * conj (c ψ) * ((q.totient : ℂ)))]
  simp only [Finset.mem_univ, if_true]
  rw [Complex.re_sum]
  rw [Finset.sum_congr rfl fun χ _ => re_mul_natCast' (c χ * conj (c χ)) q.totient]
  rw [Finset.sum_congr rfl fun χ _ => by rw [(norm_sq_eq_re_mul_conj (c χ)).symm]]
  rw [← Finset.sum_mul, mul_comm]

end Route2

/-!
### Route 2: character expansion of the Goldbach sum

The exact finite identity expressing the single Goldbach sum `SG n t` on a major arc
`t = a/q + β` as a Dirichlet-character series plus an explicit "primes dividing `q`"
error term: `SG n (a/q + β) = φ(q)⁻¹ · ∑_χ χ(a) τ(χ⁻¹) SChi n q χ β + (non-coprime part)`.
This bridges the frozen integrand to the character mean-square route: with
`char_L2_dilution` it converts arc sums of `‖SG‖²` into character sums
`∑_χ |τ(χ⁻¹)|² · ‖SChi χ‖²`, the point where the zero-free-strip / large-sieve
input enters.
-/

section CharExpand
open scoped ComplexConjugate Classical
open Finset

/-- The single Goldbach sum `∑_{k ≤ n} w(k) · E(k·t)`. -/
noncomputable def SG (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (GW k : ℂ) * GE ((k:ℝ) * t)

/-- The character-twisted partial sum `∑_{k ≤ n} χ(k) · w(k) · E(k·β)`. -/
noncomputable def SChi (n q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), χ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ) * β)

/-- A Dirichlet character inverts on units: `χ (j⁻¹) = (χ j)⁻¹`. -/
theorem chi_apply_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {j : ZMod q}
    (hj : IsUnit j) : χ (j⁻¹) = (χ j)⁻¹ := by
  have hcop : (j.val).Coprime q :=
    (ZMod.isUnit_iff_coprime j.val q).mp (by rwa [ZMod.natCast_zmod_val])
  have hnz : (χ j : ℂ) ≠ 0 := by
    intro hc
    have h1 : ‖χ j‖ = 1 := by rw [← hj.unit_spec]; exact χ.unit_norm_eq_one hj.unit
    rw [hc] at h1
    simp at h1
  have h1 : χ j * χ (j⁻¹) = 1 := by
    have hj2 : j = ((j.val : ℕ) : ZMod q) := (ZMod.natCast_zmod_val j).symm
    rw [hj2, ← map_mul, ZMod.coe_mul_inv_eq_one j.val hcop, map_one]
  exact mul_left_cancel₀ hnz (h1.trans (mul_inv_cancel₀ hnz).symm)

/-- `E(k·a/q)` is the standard additive character at `k·a` modulo `q`. -/
theorem eq_stdAddChar (q : ℕ) [NeZero q] (k a : ℕ) :
    GE ((k:ℝ) * (a:ℝ) / (q:ℝ)) = ZMod.stdAddChar (((k * a : ℕ) : ZMod q)) := by
  have hcast : ZMod.stdAddChar (((k * a : ℕ) : ZMod q))
      = ZMod.stdAddChar (((k * a : ℕ) : ℤ) : ZMod q) := by
    rw [Int.cast_natCast]
  rw [GE, hcast, ZMod.stdAddChar_coe ((k * a : ℕ) : ℤ)]
  congr 1
  push_cast
  ring

/-- **Pointwise character expansion on units.** For units `a, k` mod `q`, the additive
character `E(k·a/q)` expands into the Dirichlet character series
`φ(q)⁻¹ · ∑_χ χ(a) · τ(χ⁻¹) · χ(k)`, where `τ` is the Gauss sum against the standard
additive character. -/
theorem stdAddChar_unit_expand {q : ℕ} [NeZero q] {a k : ZMod q} (ha : IsUnit a)
    (hk : IsUnit k) :
    ZMod.stdAddChar (k * a) = ((q.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ a * gaussSum χ⁻¹ ZMod.stdAddChar * χ k := by
  classical
  have hφ : ((q.totient : ℕ) : ℂ) ≠ 0 := by
    have hp : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hkey : ∀ j : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j
      = if j = k * a then ((q.totient : ℂ)) else 0 := by
    intro j
    by_cases hj : IsUnit j
    · have h1 : ∀ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j = χ (j⁻¹) * χ (k * a) := by
        intro χ
        rw [MulChar.inv_apply_eq_inv', ← chi_apply_inv χ hj, ← map_mul, ← map_mul, ← map_mul]
        exact congrArg χ (by ring)
      rw [Finset.sum_congr rfl (fun χ _ => h1 χ),
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hj (k * a)]
    · have h1 : ∀ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j = 0 := by
        intro χ
        rw [MulChar.inv_apply_eq_inv', MulCharClass.map_nonunit χ hj, inv_zero, mul_zero]
      rw [Finset.sum_congr rfl (fun χ _ => h1 χ), Finset.sum_const_zero, if_neg]
      intro hc
      exact hj (by rw [hc]; exact IsUnit.mul hk ha)
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ a * gaussSum χ⁻¹ ZMod.stdAddChar * χ k
      = ∑ j : ZMod q, ZMod.stdAddChar j *
          ∑ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j := by
    calc ∑ χ : DirichletCharacter ℂ q, χ a * gaussSum χ⁻¹ ZMod.stdAddChar * χ k
        = ∑ χ : DirichletCharacter ℂ q, ∑ j : ZMod q,
            χ a * χ k * χ⁻¹ j * ZMod.stdAddChar j := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [gaussSum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            χ a * χ k * χ⁻¹ j * ZMod.stdAddChar j := Finset.sum_comm
      _ = ∑ j : ZMod q, ZMod.stdAddChar j *
            ∑ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul,
            mul_comm (∑ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j) (ZMod.stdAddChar j)]
  have hfin : ∑ j : ZMod q, ZMod.stdAddChar j *
        (∑ χ : DirichletCharacter ℂ q, χ a * χ k * χ⁻¹ j)
      = ZMod.stdAddChar (k * a) * ((q.totient : ℂ)) := by
    rw [Finset.sum_congr rfl (fun j _ => by rw [hkey j]), Finset.sum_eq_single (k * a)
      (fun j _ hj => by rw [if_neg hj, mul_zero])
      (fun hc => absurd (Finset.mem_univ (k * a)) hc), if_pos rfl]
  rw [hsum, hfin, mul_comm (ZMod.stdAddChar (k * a)) ((q.totient : ℂ)), ← mul_assoc,
    inv_mul_cancel₀ hφ, one_mul]

/-- Splitting a finite sum by a decidable predicate. -/
lemma sum_range_eq_filter_add_filter_not (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (g : ℕ → ℂ) :
    ∑ k ∈ Finset.range (n + 1), g k
      = ∑ k ∈ (Finset.range (n + 1)).filter p, g k
        + ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ p k), g k := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : p k <;> simp [hk]

/-- Unit-arc summand: the character series contribution. -/
theorem GW_mul_GE_eq (q : ℕ) [NeZero q] (a k : ℕ) (ha : Nat.Coprime a q)
    (hk : IsUnit ((k:ℕ):ZMod q)) (β : ℝ) :
    (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β))
      = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ ((a:ℕ):ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
            (χ ((k:ℕ):ZMod q) * (GW k : ℂ) * GE ((k:ℝ) * β)) := by
  have hphase : (k:ℝ) * ((a:ℝ)/(q:ℝ) + β) = (k:ℝ)*(a:ℝ)/(q:ℝ) + (k:ℝ)*β := by ring
  have hau : IsUnit ((a:ℕ):ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [hphase, ← GE_add, eq_stdAddChar q, Nat.cast_mul, stdAddChar_unit_expand hau hk]
  rw [show (GW k : ℂ) * ((((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ ((a:ℕ):ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * χ ((k:ℕ):ZMod q))
      * GE ((k:ℝ) * β))
      = (((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ ((a:ℕ):ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * χ ((k:ℕ):ZMod q))
        * ((GW k : ℂ) * GE ((k:ℝ) * β)) from by ring, mul_assoc, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ => by ring

/-- **Character expansion of the Goldbach sum on a major arc.** For `(a,q)=1`,
`t = a/q + β`:
`SG n t = φ(q)⁻¹ · ∑_χ χ(a) τ(χ⁻¹) SChi n q χ β + (sum over k not coprime to q)`.
The last sum is supported on primes dividing `q`, hence bounded by `log q`. -/
theorem SG_char_expansion (n q : ℕ) [NeZero q] (a : ℕ) (ha : Nat.Coprime a q) (β : ℝ) :
    SG n ((a:ℝ)/(q:ℝ) + β)
      = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ ((a:ℕ):ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β
        + ∑ k ∈ Finset.range (n+1),
            if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β)) := by
  classical
  have hun : ∑ k ∈ (Finset.range (n+1)).filter (fun (k : ℕ) => IsUnit (k:ZMod q)),
      (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β))
      = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ ((a:ℕ):ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β := by
    rw [Finset.sum_congr rfl fun (k : ℕ) (hk : k ∈ (Finset.range (n+1)).filter
        (fun (k : ℕ) => IsUnit (k:ZMod q))) =>
      GW_mul_GE_eq q a k ha ((Finset.mem_filter.mp hk).2) β,
      ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum, SChi, sum_range_eq_filter_add_filter_not n
      (fun (k : ℕ) => IsUnit (k:ZMod q)) _]
    have hz : ∑ k ∈ (Finset.range (n+1)).filter (fun (k : ℕ) => ¬ IsUnit (k:ZMod q)),
        χ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ) * β) = 0 :=
      Finset.sum_eq_zero fun (k : ℕ) (hk : k ∈ (Finset.range (n+1)).filter
          (fun (k : ℕ) => ¬ IsUnit (k:ZMod q))) => by
        rw [MulCharClass.map_nonunit χ (Finset.mem_filter.mp hk).2, zero_mul, zero_mul]
    rw [hz, add_zero]
  have hnon : ∑ k ∈ (Finset.range (n+1)).filter (fun (k : ℕ) => ¬ IsUnit (k:ZMod q)),
      (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β))
      = ∑ k ∈ Finset.range (n+1),
          if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun (k : ℕ) (_ : k ∈ Finset.range (n+1)) => ?_
    by_cases hk : IsUnit (k:ZMod q) <;> simp [hk]
  rw [SG, sum_range_eq_filter_add_filter_not n (fun (k : ℕ) => IsUnit (k:ZMod q)) _, hun, hnon]

/-- The standard exponential has norm `1` on the real line. -/
theorem norm_GE (x : ℝ) : ‖GE x‖ = 1 := by
  rw [GE, Complex.norm_exp]
  have hre : ((2 * Real.pi * x : ℝ) * Complex.I).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, Real.exp_zero]
/-- **Error bound for the character expansion.** The non-coprime part of the Goldbach sum
is supported on the primes dividing `q` (each contributing at most `log p`), so its total
mass is at most `log q`: a sub-polynomial error, negligible against `εn`. -/
theorem abs_nonunit_error_le (n q : ℕ) [NeZero q] (a : ℕ) (β : ℝ) :
    ‖∑ k ∈ Finset.range (n+1),
        if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β))‖
      ≤ Real.log q := by
  classical
  have hterm : ∀ k ∈ Finset.range (n+1),
      ‖(if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β)))‖
        ≤ (if IsUnit (k:ZMod q) then 0 else GW k) := by
    intro k _
    by_cases hk : IsUnit (k:ZMod q)
    · rw [if_pos hk, if_pos hk]
      exact by norm_num
    · rw [if_neg hk, if_neg hk, Complex.norm_mul, norm_GE, mul_one]
      norm_cast
      rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (GW_nonneg k)).le
  have htri := norm_sum_le (Finset.range (n+1))
    (fun k => (if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β))))
  refine htri.trans ?_
  have hq0 : 0 < q := NeZero.pos q
  have hsum2 : ∑ k ∈ Finset.range (n+1),
      ‖(if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a:ℝ)/(q:ℝ) + β)))‖
      ≤ ∑ k ∈ Finset.range (n+1), (if IsUnit (k:ZMod q) then 0 else GW k) :=
    Finset.sum_le_sum hterm
  refine hsum2.trans ?_
  -- the nonzero contributions are exactly the primes `k ∣ q`, whose weights sum to `log q`
  set S := (Finset.range (n+1)).filter
    (fun k => Nat.Prime k ∧ ¬ IsUnit (k:ZMod q)) with hS
  have hsub : S ⊆ Nat.primeFactors q := by
    intro k hk
    have hk2 := Finset.mem_filter.mp hk
    rw [Nat.mem_primeFactors]
    have hdvd : k ∣ q := by
      by_contra hnd
      exact hk2.2.2 (ZMod.isUnit_prime_of_not_dvd hk2.2.1 hnd)
    exact ⟨hk2.2.1, hdvd, NeZero.ne q⟩
  have hstep : ∑ k ∈ Finset.range (n+1), (if IsUnit (k:ZMod q) then 0 else GW k)
      = ∑ k ∈ S, Real.log k := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun (k : ℕ) (_ : k ∈ Finset.range (n+1)) => ?_
    by_cases hu : IsUnit (k:ZMod q) <;> by_cases hp : Nat.Prime k <;> simp [hu, hp, GW]
  have hlogprod : Real.log (∏ p ∈ Nat.primeFactors q, (p:ℝ))
      = ∑ p ∈ Nat.primeFactors q, Real.log (p:ℝ) :=
    Real.log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
  have hprodle : (∏ p ∈ Nat.primeFactors q, (p:ℝ)) ≤ (q:ℝ) := by
    have h := Nat.prod_primeFactors_dvd q
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hq0 h)
  have hlogle : Real.log (∏ p ∈ Nat.primeFactors q, (p:ℝ)) ≤ Real.log (q:ℝ) :=
    Real.log_le_log (Finset.prod_pos (fun p hp => Nat.cast_pos.mpr
      ((Nat.mem_primeFactors.mp hp).1.pos))) hprodle
  calc ∑ k ∈ Finset.range (n+1), (if IsUnit (k:ZMod q) then 0 else GW k)
      = ∑ k ∈ S, Real.log k := hstep
    _ ≤ ∑ p ∈ Nat.primeFactors q, Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hi).1.one_le))
    _ = Real.log (∏ p ∈ Nat.primeFactors q, (p:ℝ)) := hlogprod.symm
    _ ≤ Real.log (q:ℝ) := hlogle

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²` over `ℂ`. -/
theorem norm_add_sq_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  nlinarith [h1, h2, norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]

/-- **Arc-sum L² bridge.** Summing the major-arc character expansion over the unit
residue classes `a mod q` and applying Dirichlet orthogonality (`char_L2_dilution`;
non-units contribute nothing because characters vanish there), the total squared mass
of the Goldbach sums over the unit arcs at offset `β` is bounded by the character
mean-square term plus the non-coprime error:
`∑_{a unit} ‖SG n (a/q+β)‖² ≤ (2/φ) ∑_χ ‖τ(χ⁻¹) SChi χ β‖² + 2φ(log q)²`. -/
theorem SG_arc_L2 (n q : ℕ) [NeZero q] (β : ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
      ‖SG n ((a.val:ℝ)/(q:ℝ) + β)‖ ^ 2
      ≤ (2 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2
        + 2 * (q.totient : ℝ) * (Real.log q) ^ 2 := by
  classical
  set F : Finset (ZMod q) := Finset.univ.filter (fun a : ZMod q => IsUnit a) with hFdef
  set c : DirichletCharacter ℂ q → ℂ :=
    fun χ => gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β with hcdef
  have hφ : ((q.totient : ℕ) : ℝ) ≠ 0 := by
    have hp : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hiff : ∀ a : ZMod q, IsUnit a ↔ a.val.Coprime q := fun a =>
    Iff.trans (by rw [ZMod.natCast_zmod_val a]) (ZMod.isUnit_iff_coprime a.val q)
  have hcard : F.card = q.totient := by
    have h1 : Fintype.card {a : ZMod q // IsUnit a} = F.card :=
      Fintype.card_of_subtype F (fun a => by simp [hFdef, Finset.mem_filter])
    have h2 : Fintype.card {a : ZMod q // IsUnit a}
        = Fintype.card {x : ZMod q // x.val.Coprime q} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    exact h1.symm.trans (h2.trans
      ((Fintype.card_congr (ZMod.unitsEquivCoprime)).symm.trans (ZMod.card_units_eq_totient q)))
  have hexp : ∀ a ∈ F, SG n ((a.val:ℝ)/(q:ℝ) + β)
      = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, c χ * χ a
        + ∑ k ∈ Finset.range (n+1),
            if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a.val:ℝ)/(q:ℝ) + β)) := by
    intro a ha
    have hcop : Nat.Coprime (a.val) q := (hiff a).mp (Finset.mem_filter.mp ha).2
    rw [SG_char_expansion n q a.val hcop β]
    have hsum : ∑ χ : DirichletCharacter ℂ q,
        χ ((a.val:ℕ):ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β
        = ∑ χ : DirichletCharacter ℂ q, c χ * χ a := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [ZMod.natCast_zmod_val a]
      simp only [hcdef]
      ring
    rw [hsum]
  have hdil : ∑ a ∈ F, ‖∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2
      = (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by
    have h1 : ∑ a ∈ F, ‖∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2
        = ∑ a : ZMod q, ‖∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ F) fun a _ hnot => ?_
      have hna : ¬ IsUnit a := fun h => by
        refine hnot ?_
        rw [hFdef]
        simp [h]
      have hz : (∑ χ : DirichletCharacter ℂ q, c χ * χ a) = 0 := by
        refine Finset.sum_eq_zero fun χ _ => ?_
        rw [MulCharClass.map_nonunit χ hna, mul_zero]
      rw [hz, norm_zero]
      norm_num
    rw [h1, char_L2_dilution q c]
  have herr : ∑ a ∈ F, ‖∑ k ∈ Finset.range (n+1),
      if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a.val:ℝ)/(q:ℝ) + β))‖ ^ 2
      ≤ (q.totient : ℝ) * (Real.log q) ^ 2 := by
    have h1 : ∑ a ∈ F, ‖∑ k ∈ Finset.range (n+1),
        if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a.val:ℝ)/(q:ℝ) + β))‖ ^ 2
        ≤ ∑ a ∈ F, (Real.log q) ^ 2 :=
      Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (abs_nonunit_error_le n q a.val β) 2
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h1
    exact h1
  calc ∑ a ∈ F, ‖SG n ((a.val:ℝ)/(q:ℝ) + β)‖ ^ 2
      ≤ ∑ a ∈ F, (2 * ‖((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2
          + 2 * ‖∑ k ∈ Finset.range (n+1),
              if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a.val:ℝ)/(q:ℝ) + β))‖ ^ 2) :=
        Finset.sum_le_sum fun a ha => by rw [hexp a ha]; exact norm_add_sq_le_two _ _
    _ = 2 * ∑ a ∈ F, ‖((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2
        + 2 * ∑ a ∈ F, ‖∑ k ∈ Finset.range (n+1),
              if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a.val:ℝ)/(q:ℝ) + β))‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * ((q.totient : ℝ))⁻¹ ^ 2 * ∑ a ∈ F, ‖∑ χ : DirichletCharacter ℂ q, c χ * χ a‖ ^ 2
        + 2 * ∑ a ∈ F, ‖∑ k ∈ Finset.range (n+1),
              if IsUnit (k:ZMod q) then 0 else (GW k : ℂ) * GE ((k:ℝ) * ((a.val:ℝ)/(q:ℝ) + β))‖ ^ 2 := by
        simp only [norm_mul, norm_inv, RCLike.norm_natCast, mul_pow]
        rw [← Finset.mul_sum]
        ring
    _ ≤ 2 * ((q.totient : ℝ))⁻¹ ^ 2 * ((q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2)
        + 2 * (q.totient : ℝ) * (Real.log q) ^ 2 := by
        rw [hdil]
        linarith [herr]
    _ = (2 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2
        + 2 * (q.totient : ℝ) * (Real.log q) ^ 2 := by
        simp only [hcdef]
        field_simp

/-- A Dirichlet character is nonzero on units. -/
theorem chi_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {j : ZMod q}
    (hj : IsUnit j) : (χ j : ℂ) ≠ 0 := by
  intro hc
  have h1 : ‖(χ j : ℂ)‖ = 1 := by
    rw [← hj.unit_spec]
    exact χ.unit_norm_eq_one hj.unit
  rw [hc] at h1
  simp at h1

/-- Conjugation of the standard exponential reverses the frequency. -/
lemma conj_GE (x : ℝ) : conj (GE x) = GE (-x) := by
  rw [GE, ← Complex.exp_conj, map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I, GE]
  congr 1
  push_cast
  ring

/-- **Parseval for the character-twisted sum.** The full-line L² norm of the
character-twisted Goldbach sum is the diagonal weight sum over units:
`∫₀¹ ‖SChi n q χ β‖² dβ = ∑_{k≤n} |χ(k)|² w(k)² = ∑_{k≤n, (k,q)=1} w(k)²`,
since characters are `1` on units and vanish off them. This is the orthogonality
input of the character mean-square route. -/
theorem SChi_L2 (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∫ β in (0:ℝ)..1, ‖SChi n q χ β‖ ^ 2
      = ∑ k ∈ Finset.range (n+1), (if IsUnit ((k:ℕ):ZMod q) then (GW k : ℝ) ^ 2 else 0) := by
  classical
  have hcontSChi : Continuous (fun β => SChi n q χ β) := by
    show Continuous (fun β => ∑ k ∈ Finset.range (n+1), χ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ)*β))
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul
      (continuous_GE.comp (continuous_const.mul continuous_id)))
  have hint : IntervalIntegrable (fun β => SChi n q χ β * conj (SChi n q χ β))
      MeasureTheory.volume 0 1 :=
    (hcontSChi.mul (Complex.continuous_conj.comp hcontSChi)).intervalIntegrable 0 1
  -- conjugate sum in terms of the inverse character (valid on units and non-units alike)
  have hconj' : ∀ β : ℝ, conj (SChi n q χ β)
      = ∑ l ∈ Finset.range (n+1), χ⁻¹ (l:ZMod q) * (GW l : ℂ) * GE (-((l:ℝ) * β)) := by
    intro β
    rw [SChi, map_sum (starRingEnd ℂ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, conj_char_apply_eq_inv, Complex.conj_ofReal, conj_GE]
  -- pointwise expansion of |SChi β|² as the (k, l) double sum
  have hpoint : ∀ β : ℝ, SChi n q χ β * conj (SChi n q χ β)
      = ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
          ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β) := by
    intro β
    rw [hconj' β, SChi, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hE : GE ((k:ℝ)*β) * GE (-((l:ℝ)*β)) = GE (((k:ℝ) - (l:ℝ)) * β) := by
      rw [GE_add]
      congr 1
      ring
    push_cast
    rw [← hE]
    ring
  -- each term integrates to the coefficient times the frequency Kronecker delta
  have hterm : ∀ k l : ℕ, (∫ β in (0:ℝ)..1,
        ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β))
      = ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q))
        * (if ((k:ℤ) - (l:ℤ) : ℤ) = 0 then (1:ℂ) else 0) := by
    intro k l
    have hfreq : ((k:ℝ) - (l:ℝ)) = (((k:ℤ) - (l:ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hfreq, intervalIntegral.integral_const_mul, integral_GE_freq]
  -- the delta collapses the double sum to the diagonal
  have hcollapse : ∀ k ∈ Finset.range (n+1),
      (∑ l ∈ Finset.range (n+1), ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q))
          * (if ((k:ℤ) - (l:ℤ) : ℤ) = 0 then (1:ℂ) else 0))
        = (if IsUnit ((k:ℕ):ZMod q) then ((GW k : ℝ) ^ 2 : ℂ) else 0) := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · by_cases hu : IsUnit ((k:ℕ):ZMod q)
      · rw [if_pos (show (((k:ℤ)-(k:ℤ):ℤ) = 0) by push_cast; ring), if_pos hu,
          MulChar.inv_apply_eq_inv', mul_inv_cancel₀ (chi_ne_zero χ hu)]
        push_cast
        ring
      · rw [if_neg hu, MulCharClass.map_nonunit χ hu]
        simp
    · intro l _ hl
      rw [if_neg (by omega), mul_zero]
    · intro hcon
      exact absurd hk hcon
  -- the complex integral identity
  have hcomplex : ∫ β in (0:ℝ)..1, SChi n q χ β * conj (SChi n q χ β)
      = ∑ k ∈ Finset.range (n+1), (if IsUnit ((k:ℕ):ZMod q) then ((GW k : ℝ) ^ 2 : ℂ) else 0) := by
    have hsumint : ∀ k : ℕ, IntervalIntegrable (fun β => ∑ l ∈ Finset.range (n+1),
          ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β))
        MeasureTheory.volume 0 1 :=
      fun k => Continuous.intervalIntegrable
        (continuous_finsetSum (Finset.range (n+1))
          (fun l _ => continuous_const_mul_GE
            (((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q))) ((k:ℝ) - (l:ℝ)))) 0 1
    have houter : (∫ β in (0:ℝ)..1, ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
          ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β))
        = ∑ k ∈ Finset.range (n+1), ∫ β in (0:ℝ)..1, ∑ l ∈ Finset.range (n+1),
          ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β) :=
      intervalIntegral.integral_finsetSum (fun k _ => hsumint k)
    have hinnerint : ∀ k : ℕ, (∫ β in (0:ℝ)..1, ∑ l ∈ Finset.range (n+1),
          ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β))
        = ∑ l ∈ Finset.range (n+1), ∫ β in (0:ℝ)..1,
          ((GW k * GW l : ℝ) : ℂ) * (χ (k:ZMod q) * χ⁻¹ (l:ZMod q)) * GE (((k:ℝ) - (l:ℝ)) * β) :=
      fun k => intervalIntegral.integral_finsetSum
        (fun l (_ : l ∈ Finset.range (n+1)) => intervalIntegrable_const_mul_GE _ _)
    simp only [hpoint]
    rw [houter, Finset.sum_congr rfl (fun k _ => hinnerint k),
      Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l)),
      Finset.sum_congr rfl (fun k hk => hcollapse k hk)]
  have hcomplexR : ∫ β, SChi n q χ β * conj (SChi n q χ β)
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1))
      = ∑ k ∈ Finset.range (n+1), (if IsUnit ((k:ℕ):ZMod q) then ((GW k : ℝ) ^ 2 : ℂ) else 0) := by
    rw [← intervalIntegral.integral_of_le (le_of_lt zero_lt_one)]
    exact hcomplex
  have hintR : MeasureTheory.Integrable (fun β => SChi n q χ β * conj (SChi n q χ β))
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    rw [← Set.uIoc_of_le (le_of_lt zero_lt_one)]
    exact IntervalIntegrable.def' hint
  -- bridge the real norm square through the real part
  have hbridge : ∫ β in (0:ℝ)..1, ‖SChi n q χ β‖ ^ 2
      = (∫ β, SChi n q χ β * conj (SChi n q χ β)
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1))).re := by
    rw [intervalIntegral.integral_of_le (le_of_lt zero_lt_one),
      MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun β =>
        norm_sq_eq_re_mul_conj (SChi n q χ β))]
    exact integral_re hintR
  rw [hbridge, hcomplexR, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hu : IsUnit ((k:ℕ):ZMod q) <;> simp [hu, Complex.ofReal_re, ← Complex.ofReal_pow]

/-- The norm of the Goldbach integrand is the squared modulus of the Goldbach sum
(`‖E‖ = 1`). -/
theorem norm_fG (n : ℕ) (t : ℝ) : ‖fG n t‖ = ‖SG n t‖ ^ 2 := by
  show ‖(∑ k ∈ Finset.range (n+1), (GW k : ℂ) * GE ((k:ℝ)*t)) ^ 2 * GE (-(n:ℝ)*t)‖
      = ‖∑ k ∈ Finset.range (n+1), (GW k : ℂ) * GE ((k:ℝ)*t)‖ ^ 2
  rw [Complex.norm_mul, norm_GE, mul_one, Complex.norm_pow]

/-- **JG is dominated by the local L² mass.** For measurable `A`, the signed integral
`JG n A` is bounded above by the L² mass of the Goldbach sum over `A`:
`JG n A ≤ ∫_{A∩[0,1]} ‖S n t‖² dt`. This converts the route bounds of
`JG_target_floor` into L² statements about the Goldbach sum. -/
theorem JG_le_L2 (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    JG n A
      ≤ ∫ x in Set.uIoc (0:ℝ) 1, (A.indicator (fun t => ‖SG n t‖ ^ 2)) x ∂MeasureTheory.volume := by
  show (intervalIntegral (fun t => A.indicator (fG n) t) (0:ℝ) 1 MeasureTheory.volume).re
      ≤ ∫ x in Set.uIoc (0:ℝ) 1, (A.indicator (fun t => ‖SG n t‖ ^ 2)) x ∂MeasureTheory.volume
  calc (intervalIntegral (fun t => A.indicator (fG n) t) (0:ℝ) 1 MeasureTheory.volume).re
      ≤ ‖(intervalIntegral (fun t => A.indicator (fG n) t) (0:ℝ) 1 MeasureTheory.volume : ℂ)‖ :=
        Complex.re_le_norm _
    _ ≤ ∫ x in Set.uIoc (0:ℝ) 1, ‖(A.indicator (fG n) x : ℂ)‖ ∂MeasureTheory.volume :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ x in Set.uIoc (0:ℝ) 1, (A.indicator (fun t => ‖SG n t‖ ^ 2)) x ∂MeasureTheory.volume := by
        refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ A
        · simp [hx, norm_fG]
        · simp [hx]

/-- Conjugation turns the character-twisted sum at `-u` into the inverse-character
sum at `u`. -/
theorem SChi_neg_conj (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    conj (SChi n q χ (-u)) = SChi n q χ⁻¹ u := by
  show conj (∑ k ∈ Finset.range (n+1), χ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ)*(-u)))
      = ∑ k ∈ Finset.range (n+1), χ⁻¹ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ)*u)
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, conj_char_apply_eq_inv, Complex.conj_ofReal, conj_GE,
    neg_mul_eq_mul_neg, neg_neg]

/-- The standard additive character lies on the unit circle. -/
theorem norm_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle x).norm_coe

/-- **Gauss-sum aggregate.** The squared Gauss sums of all Dirichlet characters mod `q`
(in inverse-character form, as they enter the arc bound) sum to `φ(q)²`. -/
theorem gaussSum_aggregate (q : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2
      = ((q.totient : ℕ) : ℝ) ^ 2 := by
  classical
  have hψ1 : ∀ x : ZMod q, ZMod.stdAddChar x * conj (ZMod.stdAddChar x) = 1 := by
    intro x
    have h1 : ‖ZMod.stdAddChar x‖ = 1 := norm_stdAddChar x
    have hnz : ZMod.stdAddChar x ≠ 0 := by
      intro hc
      rw [hc] at h1
      simp at h1
    have hz : ZMod.stdAddChar x * conj (ZMod.stdAddChar x)
        = ZMod.stdAddChar x * (ZMod.stdAddChar x)⁻¹ := by
      rw [RCLike.mul_conj, h1]
      norm_num
      rw [mul_inv_cancel₀ hnz]
    rw [hz, mul_inv_cancel₀ hnz]
  have hcard : (Finset.univ.filter (fun x : ZMod q => IsUnit x)).card = q.totient := by
    have h1 : Fintype.card {a : ZMod q // IsUnit a}
        = (Finset.univ.filter (fun x : ZMod q => IsUnit x)).card :=
      Fintype.card_of_subtype _ (by simp)
    have h2 : Fintype.card {a : ZMod q // IsUnit a}
        = Fintype.card {x : ZMod q // x.val.Coprime q} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun a => Iff.trans
        (by rw [ZMod.natCast_zmod_val a]) (ZMod.isUnit_iff_coprime a.val q)))
    exact h1.symm.trans (h2.trans
      ((Fintype.card_congr (ZMod.unitsEquivCoprime)).symm.trans (ZMod.card_units_eq_totient q)))
  -- dual-side Dirichlet orthogonality
  have hinner : ∀ x y : ZMod q, (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y)
      = if IsUnit x ∧ x = y then ((q.totient : ℕ) : ℂ) else 0 := by
    intro x y
    by_cases hx : IsUnit x
    · have hconv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ x = χ x⁻¹ := fun χ => by
        rw [MulChar.inv_apply_eq_inv', ← chi_apply_inv χ hx]
      rw [Finset.sum_congr rfl (fun χ _ => by rw [hconv χ]),
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y]
      by_cases hxy : x = y
      · rw [if_pos hxy, if_pos (show IsUnit x ∧ x = y from ⟨hx, hxy⟩)]
      · simp [hxy]
    · rw [if_neg (fun hc => hx hc.1)]
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [MulChar.inv_apply_eq_inv', MulCharClass.map_nonunit χ hx, inv_zero, zero_mul]
  -- pointwise expansion of the squared modulus as a double sum
  have hexpand : ∀ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * conj (gaussSum χ⁻¹ ZMod.stdAddChar)
      = ∑ x : ZMod q, ∑ y : ZMod q,
          ZMod.stdAddChar x * conj (ZMod.stdAddChar y) * (χ⁻¹ x * χ y) := by
    intro χ
    have h1 : gaussSum χ⁻¹ ZMod.stdAddChar
        = ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar a := rfl
    rw [h1, map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul (starRingEnd ℂ), conj_char_apply_eq_inv, inv_inv]
    ring
  have hswap : ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ∑ y : ZMod q,
      ZMod.stdAddChar x * conj (ZMod.stdAddChar y) * (χ⁻¹ x * χ y)
    = ∑ x : ZMod q, ∑ y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
      ZMod.stdAddChar x * conj (ZMod.stdAddChar y) * (χ⁻¹ x * χ y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun χ _ => norm_sq_eq_re_mul_conj (gaussSum χ⁻¹ ZMod.stdAddChar)),
    ← Complex.re_sum, Finset.sum_congr rfl (fun χ _ => hexpand χ), hswap]
  -- evaluate the inner character sum pointwise
  have hpoint : ∀ x y : ZMod q,
      ∑ χ : DirichletCharacter ℂ q,
        ZMod.stdAddChar x * conj (ZMod.stdAddChar y) * (χ⁻¹ x * χ y)
      = if IsUnit x ∧ x = y then
          ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ) else 0 := by
    intro x y
    rw [← Finset.mul_sum, hinner x y]
    by_cases h : IsUnit x ∧ x = y
    · rw [if_pos h, if_pos h, h.2]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpoint x y))]
  -- non-units contribute nothing; each unit pairs only with itself
  have hzero : ∀ x : ZMod q, ¬IsUnit x → ∑ y : ZMod q,
      (if IsUnit x ∧ x = y then
        ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ) else 0) = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    exact if_neg (fun hc => hx hc.1)
  have hstep : ∑ x : ZMod q, ∑ y : ZMod q,
      (if IsUnit x ∧ x = y then
        ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ) else 0)
    = ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x),
        ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ) := by
    refine (Finset.sum_subset (Finset.filter_subset (fun x : ZMod q => IsUnit x) Finset.univ)
      (fun x _ hx => hzero x (fun hc => hx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hc⟩)))).symm.trans ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    have hu : IsUnit x := (Finset.mem_filter.mp hx).2
    have hy : ∀ y : ZMod q, (if IsUnit x ∧ x = y then
        ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ) else 0)
      = (if x = y then
        ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ) else 0) := by
      intro y
      by_cases h : x = y
      · rw [if_pos (show IsUnit x ∧ x = y from ⟨hu, h⟩), if_pos h]
      · simp [h, hu]
    rw [Finset.sum_congr rfl (fun y _ => hy y), Finset.sum_ite_eq,
      if_pos (Finset.mem_univ x)]
  rw [hstep]
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x),
      ZMod.stdAddChar x * conj (ZMod.stdAddChar x) * ((q.totient : ℕ) : ℂ)
    = ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x), ((q.totient : ℕ) : ℂ) :=
    Finset.sum_congr rfl (fun x _ => by rw [hψ1 x, one_mul])
  rw [hsum1, Finset.sum_const, nsmul_eq_mul, hcard, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im]
  ring

/-- **Integrated arc mass.** Integrating the arc-sum L² bridge over a symmetric phase
interval `[-δ, δ]` pulls the constant Gauss-sum factors out of the β-integral:
`∫_{-δ}^{δ} ∑_a ‖SG n (a/q+β)‖² dβ ≤ (2/φ) ∑_χ ‖τ(χ⁻¹)‖² · ∫_{-δ}^{δ} ‖SChi χ β‖² dβ
+ 4φ(log q)²δ`. -/
theorem arcMass_integral_bound (n q : ℕ) [NeZero q] (δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ β in (-δ:ℝ)..δ, ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
        ‖SG n ((a.val:ℝ)/(q:ℝ) + β)‖ ^ 2
      ≤ (2 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2)
        + 4 * (q.totient : ℝ) * (Real.log q) ^ 2 * δ := by
  classical
  have hSGc : Continuous (SG n) := by
    show Continuous (fun t : ℝ => ∑ k ∈ Finset.range (n+1), (GW k : ℂ) * GE ((k:ℝ)*t))
    exact continuous_finsetSum _ (fun k _ => continuous_summand_GE n k)
  have hSChic : ∀ χ : DirichletCharacter ℂ q, Continuous (fun β : ℝ => SChi n q χ β) := by
    intro χ
    show Continuous (fun β : ℝ => ∑ k ∈ Finset.range (n+1),
      χ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ)*β))
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul
      (continuous_GE.comp (continuous_const.mul continuous_id)))
  have hLcont : Continuous (fun β : ℝ => ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
      ‖SG n ((a.val:ℝ)/(q:ℝ) + β)‖ ^ 2) :=
    continuous_finsetSum _ (fun a _ =>
      (hSGc.norm.pow 2).comp (continuous_const.add continuous_id))
  have hLint := (hLcont.intervalIntegrable (-δ:ℝ) δ :
    IntervalIntegrable _ MeasureTheory.volume _ _)
  have hRcont1 : Continuous (fun β : ℝ => (2 / (q.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ (fun χ _ =>
      ((show Continuous fun _ : ℝ => gaussSum χ⁻¹ ZMod.stdAddChar from
        continuous_const).mul (hSChic χ)).norm.pow 2))
  have hRcont : Continuous (fun β : ℝ => (2 / (q.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2
      + 2 * (q.totient : ℝ) * (Real.log q) ^ 2) :=
    hRcont1.add continuous_const
  have hRint := (hRcont.intervalIntegrable (-δ:ℝ) δ :
    IntervalIntegrable _ MeasureTheory.volume _ _)
  have hRint1 := (hRcont1.intervalIntegrable (-δ:ℝ) δ :
    IntervalIntegrable _ MeasureTheory.volume _ _)
  have hRint2 : IntervalIntegrable (fun _ : ℝ => 2 * (q.totient : ℝ) * (Real.log q) ^ 2)
      MeasureTheory.volume (-δ:ℝ) δ :=
    (continuous_const (y := 2 * (q.totient : ℝ) * (Real.log q) ^ 2)).intervalIntegrable
      (-δ:ℝ) δ
  refine le_trans (intervalIntegral.integral_mono (show (-δ:ℝ) ≤ δ by linarith) hLint hRint
    (fun β => SG_arc_L2 n q β)) ?_
  -- evaluate the right-hand integral
  have hintχ : ∀ χ : DirichletCharacter ℂ q,
      IntervalIntegrable (fun β : ℝ => ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2)
        MeasureTheory.volume (-δ:ℝ) δ := by
    intro χ
    exact (((show Continuous fun _ : ℝ => gaussSum χ⁻¹ ZMod.stdAddChar from
      continuous_const).mul (hSChic χ)).norm.pow 2).intervalIntegrable _ _
  have hintχ2 : ∀ χ : DirichletCharacter ℂ q,
      ∫ β in (-δ:ℝ)..δ, ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2
        = ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * ∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2 := by
    intro χ
    have e1 : (-δ:ℝ) ≤ δ := by linarith
    rw [intervalIntegral.integral_of_le e1,
      MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun β => by
        rw [norm_mul, mul_pow]),
      MeasureTheory.integral_const_mul,
      (intervalIntegral.integral_of_le e1).symm]
  have hRHS : ∫ β in (-δ:ℝ)..δ, ((2 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      ‖gaussSum χ⁻¹ ZMod.stdAddChar * SChi n q χ β‖ ^ 2
      + 2 * (q.totient : ℝ) * (Real.log q) ^ 2)
    = (2 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2)
      + 4 * (q.totient : ℝ) * (Real.log q) ^ 2 * δ := by
    rw [intervalIntegral.integral_add hRint1 hRint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun χ _ => hintχ χ),
      Finset.sum_congr rfl (fun χ _ => hintχ2 χ)]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (δ:ℝ) - (-δ) = 2 * δ from by ring]
    ring
  rw [hRHS]

/-- The unit-restricted diagonal weight sum `∑_{k≤n, (k,q)=1} w(k)²`. -/
noncomputable def Wsq (n q : ℕ) [NeZero q] : ℝ :=
  ∑ k ∈ Finset.range (n+1), (if IsUnit ((k:ℕ):ZMod q) then (GW k : ℝ) ^ 2 else 0)

lemma Wsq_nonneg (n q : ℕ) [NeZero q] : 0 ≤ Wsq n q :=
  Finset.sum_nonneg (fun k _ => by by_cases h : IsUnit ((k:ℕ):ZMod q) <;> simp [h] <;>
    positivity)

/-- **Short-phase arc mass.** For `δ ≤ 1`, the Goldbach arc mass over the symmetric phase
interval is bounded by twice the unit diagonal weight plus the non-coprime error:
`∫_{-δ}^{δ} ∑_a ‖SG n (a/q+β)‖² dβ ≤ 4φ·Wsq(n,q) + 4φ(log q)²δ`. -/
theorem arcMass_bound (n q : ℕ) [NeZero q] (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ β in (-δ:ℝ)..δ, ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
        ‖SG n ((a.val:ℝ)/(q:ℝ) + β)‖ ^ 2
      ≤ 4 * (q.totient : ℝ) * Wsq n q + 4 * (q.totient : ℝ) * (Real.log q) ^ 2 * δ := by
  classical
  have hSChic : ∀ χ : DirichletCharacter ℂ q, Continuous (fun β : ℝ => SChi n q χ β) := by
    intro χ
    show Continuous (fun β : ℝ => ∑ k ∈ Finset.range (n+1),
      χ (k:ZMod q) * (GW k : ℂ) * GE ((k:ℝ)*β))
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul
      (continuous_GE.comp (continuous_const.mul continuous_id)))
  have hcontχ : ∀ χ : DirichletCharacter ℂ q, Continuous (fun β : ℝ => ‖SChi n q χ β‖ ^ 2) :=
    fun χ => (hSChic χ).norm.pow 2
  have hpt : ∀ χ : DirichletCharacter ℂ q, ∀ u : ℝ,
      ‖SChi n q χ (-u)‖ = ‖SChi n q χ⁻¹ u‖ := by
    intro χ u
    rw [← Complex.norm_conj, SChi_neg_conj]
  refine le_trans (arcMass_integral_bound n q δ hδ) ?_
  -- each symmetric character integral is at most twice the full-line diagonal mass
  have hpair : ∀ χ : DirichletCharacter ℂ q,
      ∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2 ≤ 2 * Wsq n q := by
    intro χ
    have hf1 : IntervalIntegrable (fun β : ℝ => ‖SChi n q χ β‖ ^ 2)
        MeasureTheory.volume (-δ:ℝ) 0 := (hcontχ χ).intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun β : ℝ => ‖SChi n q χ β‖ ^ 2)
        MeasureTheory.volume (0:ℝ) δ := (hcontχ χ).intervalIntegrable _ _
    have hnegint : ∫ β in (-δ:ℝ)..0, ‖SChi n q χ β‖ ^ 2
        = ∫ u in (0:ℝ)..δ, ‖SChi n q χ (-u)‖ ^ 2 :=
      (intervalIntegral.integral_comp_neg (f := fun u : ℝ => ‖SChi n q χ u‖ ^ 2)
          (a := (0:ℝ)) (b := δ)).symm
    have h1 : ∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2
        = (∫ β in (-δ:ℝ)..0, ‖SChi n q χ β‖ ^ 2) + ∫ β in (0:ℝ)..δ, ‖SChi n q χ β‖ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
    have hsplit : ∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2
        = (∫ u in (0:ℝ)..δ, ‖SChi n q χ (-u)‖ ^ 2) + ∫ u in (0:ℝ)..δ, ‖SChi n q χ u‖ ^ 2 := by
      rw [h1, hnegint]
    rw [hsplit]
    have hneg : Continuous (fun u : ℝ => ‖SChi n q χ (-u)‖ ^ 2) :=
      (hcontχ χ).comp continuous_id.neg
    have h1 : ∫ u in (0:ℝ)..δ, ‖SChi n q χ (-u)‖ ^ 2
        ≤ ∫ u in (0:ℝ)..1, ‖SChi n q χ⁻¹ u‖ ^ 2 := by
      refine le_trans (intervalIntegral.integral_mono_interval (le_refl _) hδ hδ1
        (Filter.Eventually.of_forall (fun u => sq_nonneg (‖SChi n q χ (-u)‖)))
        (hneg.intervalIntegrable (0:ℝ) 1 :
          IntervalIntegrable _ MeasureTheory.volume _ _)) ?_
      rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
        MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun u => by
          rw [hpt χ u]),
        intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    have h2 : ∫ u in (0:ℝ)..δ, ‖SChi n q χ u‖ ^ 2
        ≤ ∫ u in (0:ℝ)..1, ‖SChi n q χ u‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (le_refl _) hδ hδ1
        (Filter.Eventually.of_forall (fun u => sq_nonneg (‖SChi n q χ u‖)))
        ((hcontχ χ).intervalIntegrable _ _)
    rw [SChi_L2 n q χ⁻¹] at h1
    rw [SChi_L2 n q χ] at h2
    have hwsq : Wsq n q = ∑ k ∈ Finset.range (n + 1), (if IsUnit ((k:ℕ):ZMod q) then (GW k : ℝ) ^ 2 else 0) := rfl
    rw [hwsq]
    refine le_trans (add_le_add (le_trans h1 le_rfl) (le_trans h2 le_rfl)) ?_
    rw [two_mul]
  have hsum : ∑ χ : DirichletCharacter ℂ q,
      ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2)
    ≤ ((q.totient : ℕ) : ℝ) ^ 2 * (2 * Wsq n q) := by
    have h1 : ∑ χ : DirichletCharacter ℂ q,
        ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2)
      ≤ ∑ χ : DirichletCharacter ℂ q,
        ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (2 * Wsq n q) :=
      Finset.sum_le_sum (fun χ _ =>
        mul_le_mul_of_nonneg_left (hpair χ) (sq_nonneg _))
    rw [← Finset.sum_mul, gaussSum_aggregate q] at h1
    exact h1
  have hφ : (0:ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hφ0 : (q.totient : ℝ) ≠ 0 := ne_of_gt hφ
  have hkey : (2 / (q.totient : ℝ)) * (((q.totient : ℕ) : ℝ) ^ 2 * (2 * Wsq n q))
      = 4 * (q.totient : ℝ) * Wsq n q := by
    field_simp
    ring
  have hc : (0:ℝ) ≤ 2 / (q.totient : ℝ) := div_nonneg (by norm_num) (le_of_lt hφ)
  have hmain : (2 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ β in (-δ:ℝ)..δ, ‖SChi n q χ β‖ ^ 2)
    ≤ 4 * (q.totient : ℝ) * Wsq n q := by
    refine le_trans (mul_le_mul_of_nonneg_left hsum hc) ?_
    rw [hkey]
  exact add_le_add hmain le_rfl

/-! ### Kernel mass bounds on symmetric intervals (skirt infrastructure) -/

lemma phase_eq_GE (x : ℝ) : GoldbachExplicitModeledMajor.phase x = GE x := rfl

lemma phase_add (x y : ℝ) : GoldbachExplicitModeledMajor.phase x * GoldbachExplicitModeledMajor.phase y
    = GoldbachExplicitModeledMajor.phase (x + y) := by
  unfold GoldbachExplicitModeledMajor.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma conj_phase (x : ℝ) : conj (GoldbachExplicitModeledMajor.phase x)
    = GoldbachExplicitModeledMajor.phase (-x) := by
  have h1 : GoldbachExplicitModeledMajor.phase x = GE x := rfl
  have h2 : GoldbachExplicitModeledMajor.phase (-x) = GE (-x) := rfl
  rw [h1, h2, conj_GE]

lemma phase_nat (k : ℕ) : GoldbachExplicitModeledMajor.phase (k:ℝ) = 1 := by
  unfold GoldbachExplicitModeledMajor.phase
  have h := Complex.exp_int_mul_two_pi_mul_I (k:ℤ)
  have he : ((2 * Real.pi * (k:ℝ) : ℝ) : ℂ) * Complex.I = ((k:ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he, h]

lemma continuous_phase : Continuous (fun x : ℝ => GoldbachExplicitModeledMajor.phase x) := by
  unfold GoldbachExplicitModeledMajor.phase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma continuous_kernel (n : ℕ) :
    Continuous (fun x : ℝ => GoldbachExplicitModeledMajor.kernel n x) := by
  unfold GoldbachExplicitModeledMajor.kernel
  exact continuous_finsetSum _ (fun k _ => continuous_phase.comp
    (continuous_const.mul continuous_id))

lemma continuous_kernel_norm (n : ℕ) :
    Continuous (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2) :=
  (continuous_kernel n).norm.pow 2

/-- Pointwise: the geometric kernel has norm at most `n+1`. -/
lemma kernel_norm_le_card (n : ℕ) (β : ℝ) :
    ‖GoldbachExplicitModeledMajor.kernel n β‖ ≤ (n + 1 : ℝ) := by
  unfold GoldbachExplicitModeledMajor.kernel
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ k : ℕ, ‖GoldbachExplicitModeledMajor.phase ((k:ℝ) * β)‖ = (1:ℝ) := fun k =>
    Complex.norm_exp_ofReal_mul_I _
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  simp

/-- Telescoping identity for the geometric kernel. -/
lemma kernel_mul_one_sub_phase (n : ℕ) (β : ℝ) :
    GoldbachExplicitModeledMajor.kernel n β * (1 - GoldbachExplicitModeledMajor.phase β)
      = 1 - GoldbachExplicitModeledMajor.phase ((n + 1 : ℕ) * β) := by
  induction n with
  | zero =>
    have h : GoldbachExplicitModeledMajor.kernel 0 β = 1 := by
      unfold GoldbachExplicitModeledMajor.kernel
      simp [GoldbachExplicitModeledMajor.phase]
    rw [h]
    simp [GoldbachExplicitModeledMajor.phase]
  | succ m ih =>
    have hsum : GoldbachExplicitModeledMajor.kernel (m + 1) β
        = GoldbachExplicitModeledMajor.kernel m β
          + GoldbachExplicitModeledMajor.phase ((m + 1 : ℕ) * β) := by
      unfold GoldbachExplicitModeledMajor.kernel
      rw [Finset.sum_range_succ]
    have hmul : GoldbachExplicitModeledMajor.phase ((m + 1 : ℕ) * β)
        * GoldbachExplicitModeledMajor.phase β
      = GoldbachExplicitModeledMajor.phase ((m + 1 + 1 : ℕ) * β) := by
      rw [phase_add]
      congr 1
      push_cast
      ring
    rw [hsum, add_mul, ih, mul_sub, mul_one, hmul]
    ring

/-- Parseval for the geometric kernel over a full period. -/
lemma kernelMass_half (n : ℕ) : GoldbachExplicitModeledMajor.kernelMass n (1/2) = (n + 1 : ℝ) := by
  have hper : ∀ β : ℝ, ‖GoldbachExplicitModeledMajor.kernel n (β + 1)‖ ^ 2
      = ‖GoldbachExplicitModeledMajor.kernel n β‖ ^ 2 := by
    intro β
    have h1 : GoldbachExplicitModeledMajor.kernel n (β + 1)
        = GoldbachExplicitModeledMajor.kernel n β := by
      unfold GoldbachExplicitModeledMajor.kernel
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ((k:ℝ)*(β+1)) = ((k:ℝ)*β + (k:ℝ)) from by ring, ← phase_add, phase_nat, mul_one]
    rw [h1]
  have hp : Function.Periodic (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2) 1 :=
    fun x => hper x
  have hshift : GoldbachExplicitModeledMajor.kernelMass n (1/2)
      = ∫ u in (0:ℝ)..1, ‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2 := by
    unfold GoldbachExplicitModeledMajor.kernelMass
    have h2 := hp.intervalIntegral_add_eq (-(1/2 : ℝ)) 0
    rw [show (-(1/2 : ℝ) + 1) = 1/2 from by ring, show ((0:ℝ) + 1) = 1 from by ring] at h2
    exact h2
  have hpoint : ∀ u : ℝ, GoldbachExplicitModeledMajor.kernel n u
        * conj (GoldbachExplicitModeledMajor.kernel n u)
      = ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
          GoldbachExplicitModeledMajor.phase (((k:ℝ) - (l:ℝ)) * u) := by
    intro u
    unfold GoldbachExplicitModeledMajor.kernel
    rw [map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [conj_phase, phase_add]
    congr 1
    ring
  have hterm : ∀ k l : ℕ, (∫ u in (0:ℝ)..1,
        GoldbachExplicitModeledMajor.phase (((k:ℝ) - (l:ℝ)) * u))
      = (if ((k:ℤ) - (l:ℤ) : ℤ) = 0 then (1:ℂ) else 0) := by
    intro k l
    have hfreq : ((k:ℝ) - (l:ℝ)) = (((k:ℤ) - (l:ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hfreq]
    exact integral_GE_freq ((k:ℤ) - (l:ℤ))
  have hcollapse : (∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
        (if ((k:ℤ) - (l:ℤ) : ℤ) = 0 then (1:ℂ) else 0))
      = ((n + 1 : ℕ) : ℂ) := by
    have hinner : ∀ k ∈ Finset.range (n+1), (∑ l ∈ Finset.range (n+1),
          (if ((k:ℤ) - (l:ℤ) : ℤ) = 0 then (1:ℂ) else 0)) = (1:ℂ) := by
      intro k hk
      rw [Finset.sum_eq_single k]
      · rw [if_pos (by push_cast; ring)]
      · intro l _ hl
        rw [if_neg (by omega)]
      · intro hcon
        exact absurd hk hcon
    calc (∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
            (if ((k:ℤ) - (l:ℤ) : ℤ) = 0 then (1:ℂ) else 0))
        = ∑ k ∈ Finset.range (n+1), (1:ℂ) := Finset.sum_congr rfl (fun k hk => hinner k hk)
      _ = ((n + 1 : ℕ) : ℂ) := by simp
  have hint1 : ∀ k l : ℕ, IntervalIntegrable
      (fun u : ℝ => GoldbachExplicitModeledMajor.phase (((k:ℝ)-(l:ℝ))*u))
      MeasureTheory.volume 0 1 :=
    fun k l => Continuous.intervalIntegrable
      (continuous_phase.comp (continuous_const.mul continuous_id)) 0 1
  have hsumint : ∀ k : ℕ, IntervalIntegrable (fun u : ℝ => ∑ l ∈ Finset.range (n+1),
        GoldbachExplicitModeledMajor.phase (((k:ℝ)-(l:ℝ))*u)) MeasureTheory.volume 0 1 :=
    fun k => Continuous.intervalIntegrable
      (continuous_finsetSum _ (fun l _ => continuous_phase.comp
        (continuous_const.mul continuous_id))) 0 1
  have hint2 : IntervalIntegrable (fun u : ℝ => GoldbachExplicitModeledMajor.kernel n u
      * conj (GoldbachExplicitModeledMajor.kernel n u)) MeasureTheory.volume 0 1 :=
    ((continuous_kernel n).mul
      (Complex.continuous_conj.comp (continuous_kernel n))).intervalIntegrable 0 1
  have hintR : MeasureTheory.Integrable (fun u : ℝ => GoldbachExplicitModeledMajor.kernel n u
      * conj (GoldbachExplicitModeledMajor.kernel n u))
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    rw [← Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hint2.def'
  have hcomplex : ∫ u in (0:ℝ)..1, GoldbachExplicitModeledMajor.kernel n u
        * conj (GoldbachExplicitModeledMajor.kernel n u)
      = ((n + 1 : ℕ) : ℂ) := by
    simp only [hpoint]
    rw [intervalIntegral.integral_finsetSum (fun k _ => hsumint k)]
    have h2 : ∀ k : ℕ, (∫ u in (0:ℝ)..1, ∑ l ∈ Finset.range (n+1),
          GoldbachExplicitModeledMajor.phase (((k:ℝ)-(l:ℝ))*u))
        = ∑ l ∈ Finset.range (n+1), (if ((k:ℤ)-(l:ℤ):ℤ) = 0 then (1:ℂ) else 0) := by
      intro k
      rw [intervalIntegral.integral_finsetSum (fun l _ => hint1 k l)]
      exact Finset.sum_congr rfl (fun l _ => hterm k l)
    rw [Finset.sum_congr rfl (fun k _ => h2 k), hcollapse]
  have hcomplexM : ∫ u, GoldbachExplicitModeledMajor.kernel n u
        * conj (GoldbachExplicitModeledMajor.kernel n u)
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1))
      = ((n + 1 : ℕ) : ℂ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hcomplex
  have hbridge : ∫ u in (0:ℝ)..1, ‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2
      = (∫ u, GoldbachExplicitModeledMajor.kernel n u
          * conj (GoldbachExplicitModeledMajor.kernel n u)
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1))).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun u =>
        norm_sq_eq_re_mul_conj (GoldbachExplicitModeledMajor.kernel n u))]
    exact integral_re hintR
  rw [hshift, hbridge, hcomplexM]
  simp

/-- The kernel mass over a symmetric interval is at most a full period's mass. -/
lemma kernelMass_le_card (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb2 : b ≤ 1/2) :
    GoldbachExplicitModeledMajor.kernelMass n b ≤ (n + 1 : ℝ) := by
  have h1 : GoldbachExplicitModeledMajor.kernelMass n b
      ≤ GoldbachExplicitModeledMajor.kernelMass n (1/2) :=
    GoldbachExplicitModeledMajor.kernelMass_mono hb (by linarith) n
  rw [kernelMass_half n] at h1
  exact h1

/-- The kernel mass over a symmetric interval is at most length times the peak. -/
lemma kernelMass_le_length (n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    GoldbachExplicitModeledMajor.kernelMass n b ≤ 2 * b * ((n + 1 : ℝ) ^ 2) := by
  have hint : IntervalIntegrable (fun β : ℝ => ‖GoldbachExplicitModeledMajor.kernel n β‖ ^ 2)
      MeasureTheory.volume (-b) b := (continuous_kernel_norm n).intervalIntegrable (-b) b
  have hconst : IntervalIntegrable (fun _ : ℝ => ((n + 1 : ℝ) ^ 2))
      MeasureTheory.volume (-b) b := continuous_const.intervalIntegrable (-b) b
  unfold GoldbachExplicitModeledMajor.kernelMass
  calc ∫ β in -b..b, ‖GoldbachExplicitModeledMajor.kernel n β‖ ^ 2
      ≤ ∫ β in -b..b, ((n + 1 : ℝ) ^ 2) :=
        intervalIntegral.integral_mono (by linarith) hint hconst
          (fun β => pow_le_pow_left₀ (by positivity) (kernel_norm_le_card n β) 2)
    _ = 2 * b * ((n + 1 : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_const, show (b:ℝ) - (-b) = 2 * b from by ring,
          smul_eq_mul]

/-- The annulus kernel mass is at most a full period's mass. -/
lemma kernelMass_annulus_le_card (n : ℕ) (h k : ℝ) (hh : 0 ≤ h) (hkh : h ≤ k) (hk2 : k ≤ 1/2) :
    GoldbachExplicitModeledMajor.kernelMass n k - GoldbachExplicitModeledMajor.kernelMass n h
      ≤ (n + 1 : ℝ) := by
  have hnonneg : 0 ≤ GoldbachExplicitModeledMajor.kernelMass n h := by
    have h0 : GoldbachExplicitModeledMajor.kernelMass n 0 = 0 := by
      unfold GoldbachExplicitModeledMajor.kernelMass
      rw [neg_zero, intervalIntegral.integral_same]
    exact h0 ▸ GoldbachExplicitModeledMajor.kernelMass_mono (by norm_num) hh n
  have h1 : GoldbachExplicitModeledMajor.kernelMass n k - GoldbachExplicitModeledMajor.kernelMass n h
      ≤ GoldbachExplicitModeledMajor.kernelMass n k := by linarith
  exact le_trans h1 (kernelMass_le_card n k (hh.trans hkh) hk2)

/-- The annulus kernel mass is at most its length times the peak. -/
lemma kernelMass_annulus_le_length (n : ℕ) (h k : ℝ) (hh : 0 ≤ h) (hkh : h ≤ k) :
    GoldbachExplicitModeledMajor.kernelMass n k - GoldbachExplicitModeledMajor.kernelMass n h
      ≤ 2 * k * ((n + 1 : ℝ) ^ 2) := by
  have hnonneg : 0 ≤ GoldbachExplicitModeledMajor.kernelMass n h := by
    have h0 : GoldbachExplicitModeledMajor.kernelMass n 0 = 0 := by
      unfold GoldbachExplicitModeledMajor.kernelMass
      rw [neg_zero, intervalIntegral.integral_same]
    exact h0 ▸ GoldbachExplicitModeledMajor.kernelMass_mono (by norm_num) hh n
  have h1 : GoldbachExplicitModeledMajor.kernelMass n k - GoldbachExplicitModeledMajor.kernelMass n h
      ≤ GoldbachExplicitModeledMajor.kernelMass n k := by linarith
  exact le_trans h1 (kernelMass_le_length n k (hh.trans hkh))

/-- The annulus kernel mass obeys both bounds. -/
theorem kernelMass_annulus_le (n : ℕ) (h k : ℝ) (hh : 0 ≤ h) (hkh : h ≤ k) (hk2 : k ≤ 1/2) :
    GoldbachExplicitModeledMajor.kernelMass n k - GoldbachExplicitModeledMajor.kernelMass n h
      ≤ min ((n + 1 : ℝ)) (2 * k * ((n + 1 : ℝ) ^ 2)) :=
  le_min (kernelMass_annulus_le_card n h k hh hkh hk2)
    (kernelMass_annulus_le_length n h k hh hkh)

/-! ### One-dimensional tail bound for the sinc kernel

The scaled kernel mass reduces to integrals of `(sin u / u)²`.  The elementary
bound `∫_X^T (sin u/u)² du ≤ 1/X` (valid for `1 ≤ X ≤ T`) controls the tail
away from the origin. -/

/-- `∫_X^T (sin u/u)² du ≤ 1/X` for `1 ≤ X ≤ T`. -/
theorem integral_sin_sq_le (X T : ℝ) (hX1 : 1 ≤ X) (hXT : X ≤ T) :
    ∫ u in X..T, (Real.sin u / u)^2 ≤ 1/X := by
  have hXpos : (0:ℝ) < X := by linarith
  have hmemL : ∀ x ∈ Set.uIcc X T, 1 ≤ x := by
    intro x hx
    rw [Set.uIcc_of_le hXT] at hx
    exact hX1.trans (Set.mem_Icc.mp hx).1
  -- antiderivative of 1/u² is -1/u
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun u => -1/u) (1/x^2) x := by
    intro x hx
    have h0 : HasDerivAt (fun u : ℝ => u⁻¹) (-1 / x^2) x :=
      (hasDerivAt_id x).inv (ne_of_gt hx)
    have h := h0.const_mul (-1)
    have hfun : (fun u : ℝ => -1 * u⁻¹) = (fun u : ℝ => -1/u) := by
      funext u; rw [inv_eq_one_div]; ring
    have hv : (-1:ℝ) * (-1 / x^2) = 1/x^2 := by ring
    rw [hfun, hv] at h
    exact h
  have hcont : ContinuousOn (fun u => 1/u^2) (Set.uIcc X T) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
    intro x hx
    exact pow_ne_zero 2 (ne_of_gt (by linarith [hmemL x hx] : (0:ℝ) < x))
  have hint : IntervalIntegrable (fun u => 1/u^2) MeasureTheory.volume X T :=
    hcont.intervalIntegrable
  have hint1 : IntervalIntegrable (fun u => (Real.sin u / u)^2) MeasureTheory.volume X T :=
    ((Real.continuous_sin.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hmemL x hx] : (0:ℝ) < x))).pow 2).intervalIntegrable
  have hpt : ∀ x ∈ Set.Icc X T, (Real.sin x / x)^2 ≤ 1/x^2 := by
    intro x hx
    have hxpos : (0:ℝ) < x := by linarith [hX1.trans (Set.mem_Icc.mp hx).1]
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (pow_pos hxpos 2))
    have h := Real.abs_sin_le_one x
    calc Real.sin x ^ 2 = |Real.sin x| ^ 2 := (sq_abs (Real.sin x)).symm
      _ ≤ 1 := by nlinarith [abs_nonneg (Real.sin x)]
  have hmono : ∫ u in X..T, (Real.sin u / u)^2 ≤ ∫ u in X..T, 1/u^2 :=
    intervalIntegral.integral_mono_on hXT hint1 hint (fun x hx => hpt x hx)
  have hfc : ∫ u in X..T, 1/u^2 = 1/X - 1/T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by linarith [hmemL x hx])) hint]
    ring
  have hTpos : (0:ℝ) < T := by linarith
  calc ∫ u in X..T, (Real.sin u / u)^2 ≤ ∫ u in X..T, 1/u^2 :=
      intervalIntegral.integral_mono_on hXT hint1 hint (fun x hx => hpt x hx)
    _ = 1/X - 1/T := hfc
    _ ≤ 1/X := by linarith [le_of_lt (div_pos one_pos hTpos)]

/-! ### Frequency decay of the kernel

On the annulus `h < |β| ≤ k` away from the integers the kernel satisfies
`|K_n(β)| ≤ 1/(2|β|)`, so the annulus mass decays like `1/(2h) = qn/(2Q)`.
This is the bound that captures the `1/β²` tail of the Dirichlet kernel. -/

/-- `|sin(πβ)| = sin(π|β|)` for `|β| ≤ 1/2`. -/
lemma abs_sin_eq_sin_abs (β : ℝ) (hβ : |β| ≤ 1/2) :
    |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
  rcases le_total 0 β with h0 | h0
  · rw [abs_of_nonneg h0]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [h0, Real.pi_pos])
      (by nlinarith [hβ, le_abs_self β, h0, Real.pi_pos]))
  · have hb : |β| = -β := abs_of_nonpos h0
    have hble : -β ≤ 1 / 2 := by rw [← hb]; exact hβ
    have hsin : Real.sin (Real.pi * β) = -Real.sin (Real.pi * (-β)) := by
      rw [← Real.sin_neg]
      congr 1
      ring
    rw [hsin, abs_neg, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [h0, Real.pi_pos])
        (by nlinarith [Real.pi_pos, hble])), hb]

/-- `|sin(πβ)| ≥ 2|β|` for `|β| ≤ 1/2`. -/
lemma abs_sin_ge_two_mul_abs (β : ℝ) (hβ : |β| ≤ 1/2) :
    2 * |β| ≤ |Real.sin (Real.pi * β)| := by
  rw [abs_sin_eq_sin_abs β hβ]
  have hpi : Real.pi * |β| ≤ Real.pi / 2 := by
    calc Real.pi * |β| ≤ Real.pi * (1 / 2) := by nlinarith [hβ, abs_nonneg β, Real.pi_pos]
      _ = Real.pi / 2 := by ring
  have h1 : 2 / Real.pi * (Real.pi * |β|) ≤ Real.sin (Real.pi * |β|) :=
    Real.mul_le_sin (by nlinarith [abs_nonneg β, Real.pi_pos]) (by linarith [hpi, Real.pi_pos])
  have h2 : (2:ℝ) / Real.pi * (Real.pi * |β|) = 2 * |β| := by
    field_simp [Real.pi_pos.ne]
  rw [h2] at h1
  exact h1

/-- The kernel is conjugate-symmetric: `K_n(-x) = conj K_n(x)`. -/
lemma kernel_neg (n : ℕ) (x : ℝ) :
    GoldbachExplicitModeledMajor.kernel n (-x) = conj (GoldbachExplicitModeledMajor.kernel n x) := by
  unfold GoldbachExplicitModeledMajor.kernel
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_phase, show (k:ℝ) * (-x) = -((k:ℝ) * x) from by ring]

/-- `|1 - phase β| = 2|sin(πβ)|`. -/
lemma norm_one_sub_phase (β : ℝ) :
    ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase β‖ = 2 * |Real.sin (Real.pi * β)| := by
  have hsplit : (1:ℂ) - GoldbachExplicitModeledMajor.phase β
      = GoldbachExplicitModeledMajor.phase (β / 2)
          * (GoldbachExplicitModeledMajor.phase (-(β / 2))
              - GoldbachExplicitModeledMajor.phase (β / 2)) := by
    have h1 := phase_add (β / 2) (β / 2)
    have h2 := phase_add (β / 2) (-(β / 2))
    have h3 : GoldbachExplicitModeledMajor.phase (0:ℝ) = 1 := by
      unfold GoldbachExplicitModeledMajor.phase; simp
    have h4 : GoldbachExplicitModeledMajor.phase (β / 2)
        * (GoldbachExplicitModeledMajor.phase (-(β / 2))
            - GoldbachExplicitModeledMajor.phase (β / 2))
        = GoldbachExplicitModeledMajor.phase (β / 2) * GoldbachExplicitModeledMajor.phase (-(β / 2))
            - GoldbachExplicitModeledMajor.phase (β / 2) * GoldbachExplicitModeledMajor.phase (β / 2) := by
      ring
    rw [show (β / 2 + β / 2 : ℝ) = β from by ring] at h1
    rw [show (β / 2 + -(β / 2) : ℝ) = 0 from by ring] at h2
    rw [h4, h2, h3, h1]
  have hdiff : GoldbachExplicitModeledMajor.phase (-(β / 2))
      - GoldbachExplicitModeledMajor.phase (β / 2)
      = -2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) := by
    unfold GoldbachExplicitModeledMajor.phase
    have hu : (2 * Real.pi * (β / 2) : ℝ) = Real.pi * β := by ring
    have hv : (2 * Real.pi * (-(β / 2)) : ℝ) = -(Real.pi * β) := by ring
    rw [hu, hv, Complex.ofReal_sin]
    have hsin : Complex.sin ((Real.pi * β : ℝ) : ℂ)
        = (Complex.exp (-((Real.pi * β : ℝ) : ℂ) * Complex.I)
            - Complex.exp (((Real.pi * β : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := rfl
    rw [hsin]
    have hI2 : (Complex.I * Complex.I : ℂ) = -1 := Complex.I_mul_I
    have hkey2 : ∀ a b : ℂ, -2 * Complex.I * ((b - a) * Complex.I / 2) = b - a := by
      intro a b
      have hexp : (-2:ℂ) * Complex.I * ((b - a) * Complex.I / 2)
          = ((-2:ℂ) * Complex.I * Complex.I) * (b - a) / 2 := by ring
      have h2 : ((-2:ℂ) * Complex.I * Complex.I) = 2 := by
        rw [show (-2:ℂ) * Complex.I * Complex.I = -2 * (Complex.I * Complex.I) from by ring, hI2]
        ring
      rw [hexp, h2]
      ring
    rw [hkey2]
    push_cast
    ring
  rw [hsplit, hdiff, norm_mul, norm_mul, norm_mul]
  have hp : ‖GoldbachExplicitModeledMajor.phase (β / 2)‖ = 1 := by
    unfold GoldbachExplicitModeledMajor.phase
    exact Complex.norm_exp_ofReal_mul_I _
  have hI : ‖(Complex.I:ℂ)‖ = 1 := Complex.norm_I
  have hsn : ‖(Real.sin (Real.pi * β) : ℂ)‖ = |Real.sin (Real.pi * β)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2c : ‖(2:ℂ)‖ = 2 := Complex.norm_two
  rw [hp, norm_neg, h2c, hI, hsn]
  ring

/-- Pointwise frequency bound: `|K_n(β)| ≤ 1/(2|β|)` away from `0` (and the integers). -/
lemma kernel_norm_le_freq (n : ℕ) (β : ℝ) (hβ0 : β ≠ 0) (hβ : |β| ≤ 1/2) :
    ‖GoldbachExplicitModeledMajor.kernel n β‖ ≤ 1 / (2 * |β|) := by
  have hkey := kernel_mul_one_sub_phase n β
  have habs : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := abs_sin_eq_sin_abs β hβ
  have hsinpos : (0:ℝ) < |Real.sin (Real.pi * β)| := by
    rw [habs]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [abs_pos.mpr hβ0, Real.pi_pos])
      (by nlinarith [abs_pos.mpr hβ0, abs_nonneg β, Real.pi_pos, hβ])
  have h1 : ‖GoldbachExplicitModeledMajor.kernel n β‖
      * ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase β‖
      = ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase ((n+1:ℕ) * β)‖ := by
    rw [← norm_mul, hkey]
  have h2 : ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase ((n+1:ℕ) * β)‖ ≤ 2 := by
    have h3 : ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase ((n+1:ℕ) * β)‖
        ≤ ‖(1:ℂ)‖ + ‖GoldbachExplicitModeledMajor.phase ((n+1:ℕ) * β)‖ := norm_sub_le _ _
    have h4 : ‖GoldbachExplicitModeledMajor.phase ((n+1:ℕ) * β)‖ = 1 := by
      unfold GoldbachExplicitModeledMajor.phase
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_one] at h3
    linarith
  have hbound : 2 * |β| ≤ |Real.sin (Real.pi * β)| := abs_sin_ge_two_mul_abs β hβ
  have hpos : (0:ℝ) < ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase β‖ := by
    rw [norm_one_sub_phase β]; linarith
  calc ‖GoldbachExplicitModeledMajor.kernel n β‖
      ≤ 2 / ‖(1:ℂ) - GoldbachExplicitModeledMajor.phase β‖ :=
        le_div_iff₀ hpos |>.mpr (le_trans (le_of_eq h1) h2)
    _ ≤ 1 / (2 * |β|) := by
        rw [norm_one_sub_phase β]
        have hx : (0:ℝ) < |β| := abs_pos.mpr hβ0
        have hs : (0:ℝ) < |Real.sin (Real.pi * β)| := hsinpos
        have hgoal : (1:ℝ) / |Real.sin (Real.pi * β)| ≤ 1 / (2 * |β|) := by
          refine (div_le_div_iff_of_pos_left (by norm_num) (by linarith) (by linarith)).mpr ?_
          exact hbound
        have hkey2 : (2:ℝ) / (2 * |Real.sin (Real.pi * β)|)
            = 1 / |Real.sin (Real.pi * β)| := by
          field_simp
        rw [hkey2]
        exact hgoal

/-- Additivity of the kernel mass over an interval: `M(k) = M(h) + 2∫_h^k |K_n|²`
(the integrand is even, so both sides of the origin contribute equally). -/
lemma kernelMass_add_interval (n : ℕ) (h k : ℝ) (hh : 0 ≤ h) (hkh : h ≤ k) :
    GoldbachExplicitModeledMajor.kernelMass n k
      = GoldbachExplicitModeledMajor.kernelMass n h
        + 2 * ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 := by
  unfold GoldbachExplicitModeledMajor.kernelMass
  have hintA : IntervalIntegrable (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      MeasureTheory.volume (-k) (-h) := (continuous_kernel_norm n).intervalIntegrable (-k) (-h)
  have hintB : IntervalIntegrable (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      MeasureTheory.volume (-h) k := (continuous_kernel_norm n).intervalIntegrable (-h) k
  have hintC : IntervalIntegrable (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      MeasureTheory.volume (-h) h := (continuous_kernel_norm n).intervalIntegrable (-h) h
  have hintD : IntervalIntegrable (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      MeasureTheory.volume h k := (continuous_kernel_norm n).intervalIntegrable h k
  have hA : (∫ x in (-k:ℝ)..(-h), ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      + (∫ x in (-h:ℝ)..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      = ∫ x in (-k:ℝ)..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals hintA hintB
  have hB : (∫ x in (-h:ℝ)..h, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      + (∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
      = ∫ x in (-h:ℝ)..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals hintC hintD
  have heven : ∀ x : ℝ, ‖GoldbachExplicitModeledMajor.kernel n (-x)‖ ^ 2
      = ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 := fun x =>
    by rw [kernel_neg, Complex.norm_conj]
  have hC : ∫ x in (-k:ℝ)..(-h), ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
      = ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 := by
    rw [← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x _ => heven x)
  rw [← hA, ← hB, hC]
  ring

/-- The annulus kernel mass decays like `1/(2h)`: `∫_{h<|β|≤k} |K_n|² ≤ 1/(2h)`. -/
lemma kernelMass_le_decay (n : ℕ) (h k : ℝ) (hh : 0 < h) (hkh : h ≤ k) (hk2 : k ≤ 1/2) :
    GoldbachExplicitModeledMajor.kernelMass n k - GoldbachExplicitModeledMajor.kernelMass n h
      ≤ 1 / (2 * h) := by
  have hsplit : GoldbachExplicitModeledMajor.kernelMass n k
      = GoldbachExplicitModeledMajor.kernelMass n h
        + 2 * ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 :=
    kernelMass_add_interval n h k (le_of_lt hh) hkh
  have hint2 : IntervalIntegrable (fun x : ℝ => 1 / (4 * x ^ 2)) MeasureTheory.volume h k := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc : ContinuousOn (fun x : ℝ => 1 / (4 * x ^ 2)) (Set.uIcc h k) := by
      rw [Set.uIcc_of_le hkh]
      exact ContinuousOn.div continuousOn_const
        (Continuous.continuousOn (by fun_prop : Continuous (fun x : ℝ => 4 * x ^ 2)))
        (fun x hx => by
          have hxpos : (0:ℝ) < x := by nlinarith [hh, hx.1]
          exact ne_of_gt (show (0:ℝ) < 4 * x ^ 2 by nlinarith [hxpos, hxpos]))
    exact hc
  have hmono : ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
      ≤ ∫ x in h..k, (1 / (4 * x ^ 2)) := by
    have hint : IntervalIntegrable (fun x : ℝ => ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2)
        MeasureTheory.volume h k := (continuous_kernel_norm n).intervalIntegrable h k
    exact intervalIntegral.integral_mono_on (by linarith) hint hint2
      (fun x hx => by
        have hxpos : (0:ℝ) < x := by nlinarith [hh, hx.1]
        have hxfreq := kernel_norm_le_freq n x (ne_of_gt hxpos) (by
          rw [abs_of_pos hxpos]; nlinarith [hx.2, hk2])
        rw [abs_of_pos hxpos] at hxfreq
        have h1 : ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
            ≤ (1 / (2 * x)) ^ 2 := pow_le_pow_left₀ (by positivity) hxfreq 2
        have h2 : (1 / (2 * x)) ^ 2 = 1 / (4 * x ^ 2) := by
          rw [div_pow, mul_pow]; norm_num
        rw [h2] at h1
        exact h1)
  have hval : ∫ x in h..k, (1 / (4 * x ^ 2)) = 1 / (4 * h) - 1 / (4 * k) := by
    have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y : ℝ => -((1:ℝ)/4)/y) (1 / (4 * x ^ 2)) x := by
      intro x hx
      have h1 := hasDerivAt_inv hx
      have h2 := h1.const_mul (-((1:ℝ)/4))
      have h3 : (fun y : ℝ => -((1:ℝ)/4)/y) = fun y : ℝ => -((1:ℝ)/4) * y⁻¹ := by
        funext y; field_simp
      rw [← h3] at h2
      have h4 : (-((1:ℝ)/4)) * (-(x ^ 2)⁻¹) = 1 / (4 * x ^ 2) := by
        field_simp
      rw [h4] at h2
      exact h2
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hderiv x (ne_of_gt (show (0:ℝ) < x by
        have hx' : x ∈ Set.Icc h k := by rwa [Set.uIcc_of_le hkh] at hx
        nlinarith [hh, hx'.1]))) hint2
    exact hres.trans (by field_simp; ring)
  have hchain : GoldbachExplicitModeledMajor.kernelMass n k
      - GoldbachExplicitModeledMajor.kernelMass n h
      = 2 * ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 := by
    rw [hsplit]; ring
  have hbound2 : 2 * ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
      ≤ 2 * (1 / (4 * h) - 1 / (4 * k)) := by
    calc 2 * ∫ x in h..k, ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
        ≤ 2 * ∫ x in h..k, 1 / (4 * x ^ 2) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 2 * (1 / (4 * h) - 1 / (4 * k)) := by rw [hval]
  have hfinal : 2 * (1 / (4 * h) - 1 / (4 * k)) ≤ 1 / (2 * h) := by
    have h6 : (0:ℝ) < k := by nlinarith [hh, hkh]
    have h7 : (0:ℝ) ≤ 1 / (2 * k) := div_nonneg (by norm_num) (by linarith)
    have h8 : 2 * (1 / (4 * h) - 1 / (4 * k)) = 1 / (2 * h) - 1 / (2 * k) := by
      field_simp
      ring
    rw [h8]
    linarith
  rw [hchain]
  exact le_trans hbound2 hfinal

/-- Bridge: `1 - phase y = -2i·phase(y/2)·sin(πy)`. -/
lemma one_sub_phase (y : ℝ) :
    (1:ℂ) - GoldbachExplicitModeledMajor.phase y
      = -2 * Complex.I * GoldbachExplicitModeledMajor.phase (y / 2)
          * (Real.sin (Real.pi * y) : ℂ) := by
  have key : ∀ E : ℂ, 1 - Complex.exp E
      = -2 * Complex.I * Complex.exp (E / 2)
          * ((Complex.exp (-(E / 2)) - Complex.exp (E / 2)) * Complex.I / 2) := by
    intro E
    have hunit : Complex.exp (E / 2) * Complex.exp (-(E / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hA2 : Complex.exp E = Complex.exp (E / 2) ^ 2 := by
      rw [pow_two, ← Complex.exp_add]
      congr 1
      ring
    have hI2 : (Complex.I * Complex.I : ℂ) = -1 := Complex.I_mul_I
    have hrw : -2 * Complex.I * Complex.exp (E / 2)
          * ((Complex.exp (-(E / 2)) - Complex.exp (E / 2)) * Complex.I / 2)
        = (Complex.I * Complex.I)
          * (Complex.exp (E / 2) ^ 2
            - Complex.exp (E / 2) * Complex.exp (-(E / 2))) := by
      ring
    rw [hA2, hrw, hI2, hunit]
    ring
  have hsin : Complex.sin ((Real.pi * y : ℝ) : ℂ)
      = (Complex.exp (-((Real.pi * y : ℝ) : ℂ) * Complex.I)
          - Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := rfl
  unfold GoldbachExplicitModeledMajor.phase
  rw [key (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I), Complex.ofReal_sin, hsin]
  have hX1 : ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I / 2
      = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    have h : (2 * Real.pi * y : ℝ) = 2 * (Real.pi * y) := by ring
    rw [h]
    push_cast
    ring
  have hX2 : ((2 * Real.pi * (y / 2) : ℝ) : ℂ) * Complex.I
      = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    have h : (2 * Real.pi * (y / 2) : ℝ) = Real.pi * y := by ring
    rw [h]
  rw [hX1, hX2]
  ring

/-- Closed form of the geometric kernel away from the integers:
`K_n(β) = phase(nβ/2) · sin(π(n+1)β) / sin(πβ)`. -/
lemma kernel_eq_phase_sin (n : ℕ) (β : ℝ) (hβ : Real.sin (Real.pi * β) ≠ 0) :
    GoldbachExplicitModeledMajor.kernel n β
      = GoldbachExplicitModeledMajor.phase ((n:ℝ) / 2 * β)
          * ((Real.sin (Real.pi * ((n:ℝ) + 1) * β)
              / Real.sin (Real.pi * β) : ℝ) : ℂ) := by
  have hp2ne : GoldbachExplicitModeledMajor.phase (β / 2) ≠ 0 := by
    unfold GoldbachExplicitModeledMajor.phase
    exact Complex.exp_ne_zero _
  have hs2c : ((Real.sin (Real.pi * β) : ℝ) : ℂ) ≠ 0 := by
    intro hz
    rw [Complex.ofReal_eq_zero] at hz
    exact hβ hz
  have hp1 : GoldbachExplicitModeledMajor.phase (((n + 1 : ℕ) * β) / 2)
      = GoldbachExplicitModeledMajor.phase ((n:ℝ) / 2 * β)
          * GoldbachExplicitModeledMajor.phase (β / 2) := by
    rw [phase_add]
    congr 1
    push_cast
    ring
  have hsinarg : (Real.pi * ((n + 1 : ℕ) * β) : ℝ) = Real.pi * ((n:ℝ) + 1) * β := by
    push_cast
    ring
  have hstep : GoldbachExplicitModeledMajor.kernel n β
      * ((Real.sin (Real.pi * β) : ℝ) : ℂ)
      = GoldbachExplicitModeledMajor.phase ((n:ℝ) / 2 * β)
          * ((Real.sin (Real.pi * ((n:ℝ) + 1) * β) : ℝ) : ℂ) := by
    have hkey := kernel_mul_one_sub_phase n β
    rw [one_sub_phase β, one_sub_phase ((n + 1 : ℕ) * β), hp1, hsinarg] at hkey
    have hD : (-2:ℂ) * Complex.I * GoldbachExplicitModeledMajor.phase (β / 2)
        * ((Real.sin (Real.pi * β) : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp2ne) hs2c
    have h2 : GoldbachExplicitModeledMajor.kernel n β
        * ((Real.sin (Real.pi * β) : ℝ) : ℂ)
        * ((-2:ℂ) * Complex.I * GoldbachExplicitModeledMajor.phase (β / 2)
            * ((Real.sin (Real.pi * β) : ℝ) : ℂ))
      = GoldbachExplicitModeledMajor.phase ((n:ℝ) / 2 * β)
        * ((Real.sin (Real.pi * ((n:ℝ) + 1) * β) : ℝ) : ℂ)
        * ((-2:ℂ) * Complex.I * GoldbachExplicitModeledMajor.phase (β / 2)
            * ((Real.sin (Real.pi * β) : ℝ) : ℂ)) := by
      have h1 := congrArg (fun z : ℂ => z * ((Real.sin (Real.pi * β) : ℝ) : ℂ)) hkey
      have h3 : GoldbachExplicitModeledMajor.kernel n β
          * ((Real.sin (Real.pi * β) : ℝ) : ℂ)
          * ((-2:ℂ) * Complex.I * GoldbachExplicitModeledMajor.phase (β / 2)
              * ((Real.sin (Real.pi * β) : ℝ) : ℂ))
        = (GoldbachExplicitModeledMajor.kernel n β
            * ((-2:ℂ) * Complex.I * GoldbachExplicitModeledMajor.phase (β / 2)
                * ((Real.sin (Real.pi * β) : ℝ) : ℂ)))
          * ((Real.sin (Real.pi * β) : ℝ) : ℂ) := by
        ring
      rw [h3, h1]
      ring
    exact mul_right_cancel₀ hD h2
  have hdiv : ((Real.sin (Real.pi * ((n:ℝ) + 1) * β) : ℝ) : ℂ)
      / ((Real.sin (Real.pi * β) : ℝ) : ℂ)
      = ((Real.sin (Real.pi * ((n:ℝ) + 1) * β) / Real.sin (Real.pi * β) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
  rw [(eq_div_iff hs2c).mpr hstep, mul_div_assoc, hdiv]

/-- The annulus integrand is real and nonnegative:
`K_n(β)²·phase(-nβ) = (sin(π(n+1)β)/sin(πβ))²`. -/
lemma kernel_sq_phase_sin (n : ℕ) (β : ℝ) (hβ : Real.sin (Real.pi * β) ≠ 0) :
    GoldbachExplicitModeledMajor.kernel n β ^ 2
        * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * β)
      = ((Real.sin (Real.pi * ((n:ℝ) + 1) * β)
          / Real.sin (Real.pi * β) : ℝ) : ℂ) ^ 2 := by
  have h1 := kernel_eq_phase_sin n β hβ
  have hpow : GoldbachExplicitModeledMajor.phase ((n:ℝ) / 2 * β) ^ 2
      = GoldbachExplicitModeledMajor.phase ((n:ℝ) * β) := by
    rw [pow_two, phase_add]
    congr 1
    ring
  have hzero : GoldbachExplicitModeledMajor.phase (0:ℝ) = 1 := by
    unfold GoldbachExplicitModeledMajor.phase
    simp
  have hunit : GoldbachExplicitModeledMajor.phase ((n:ℝ) * β)
      * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * β) = 1 := by
    rw [phase_add, show (((n:ℝ) * β + -(n:ℝ) * β):ℝ) = 0 from by ring, hzero]
  rw [h1, mul_pow, hpow, mul_right_comm, hunit, one_mul]

end CharExpand

section Ramanujan

/-- `GE` at a natural multiple of `x` is a power of `GE x`. -/
lemma GE_mul_nat (x : ℝ) (b : ℕ) : GE (x * b) = GE x ^ b := by
  induction b with
  | zero => simp [GE]
  | succ k ih =>
    have h : x * ((k:ℝ) + 1) = x * (k:ℝ) + x := by ring
    rw [Nat.cast_add_one, pow_succ, h, ← GE_add, ih]

/-- `GE` at a natural number is `1`. -/
lemma GE_nat_eq_one (k : ℕ) : GE (k:ℝ) = 1 := by
  have h : GE (k:ℝ) = GoldbachExplicitModeledMajor.phase (k:ℝ) := rfl
  rw [h]
  exact phase_nat k

/-- Complete additive-character sum over one period:
`∑_{b<m} e(nb/m) = m` if `m ∣ n`, and `0` otherwise. -/
lemma complete_char_sum (m n : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m, GE ((n:ℝ) * b / m)
      = if m ∣ n then ((m:ℕ):ℂ) else 0 := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ b : ℕ, GE ((n:ℝ) * b / m) = GE ((n:ℝ) / m) ^ b := by
    intro b
    have h : ((n:ℝ) * b / m : ℝ) = ((n:ℝ) / m) * b := by rw [mul_div_right_comm]
    rw [h, GE_mul_nat]
  simp only [hterm]
  have hkey : GE ((n:ℝ) / m) = 1 ↔ m ∣ n := by
    have hshape : ((2 * Real.pi * ((n:ℝ) / m) : ℝ) : ℂ) * Complex.I
        = 2 * Real.pi * Complex.I * (n:ℂ) / (m:ℂ) := by
      push_cast
      ring
    unfold GE
    rw [hshape, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne']
  by_cases hd : m ∣ n
  · rw [hkey.mpr hd, if_pos hd]
    simp
  · have hζ1 : GE ((n:ℝ) / m) ≠ 1 := fun h => hd (hkey.mp h)
    have hζm : GE ((n:ℝ) / m) ^ m = 1 := by
      have h : (((n:ℝ) / m) * m : ℝ) = (n:ℝ) := by field_simp
      rw [← GE_mul_nat, h, GE_nat_eq_one]
    rw [if_neg hd, geom_sum_eq hζ1 m, hζm]
    simp


/-- `GE` at the negation is the inverse of `GE`. -/
lemma GE_neg (x : ℝ) : GE (-x) = (GE x)⁻¹ := by
  have h := GE_add (-x) x
  rw [neg_add_cancel, GE_zero] at h
  exact eq_inv_of_mul_eq_one_left h

/-- `e(n/m) = 1` iff `m ∣ n`. -/
lemma GE_div_eq_one_iff (m n : ℕ) (hm : 0 < m) : GE ((n:ℝ) / m) = 1 ↔ m ∣ n := by
  have hshape : ((2 * Real.pi * ((n:ℝ) / m) : ℝ) : ℂ) * Complex.I
      = 2 * Real.pi * Complex.I * (n:ℂ) / (m:ℂ) := by
    push_cast
    ring
  unfold GE
  rw [hshape, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne']

/-- `e(-n/m) = 1` iff `m ∣ n`. -/
lemma GE_neg_div_eq_one_iff (m n : ℕ) (hm : 0 < m) : GE (-(n:ℝ) / m) = 1 ↔ m ∣ n := by
  rw [neg_div, GE_neg, inv_eq_one, GE_div_eq_one_iff m n hm]

/-- Complete additive-character sum with negative frequency:
`∑_{b<m} e(-nb/m) = m` if `m ∣ n`, and `0` otherwise. -/
lemma complete_char_sum_neg (m n : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m, GE (-(n:ℝ) * b / m)
      = if m ∣ n then ((m:ℕ):ℂ) else 0 := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ b : ℕ, GE (-(n:ℝ) * b / m) = GE (-(n:ℝ) / m) ^ b := by
    intro b
    have h : ((-(n:ℝ)) * b / m : ℝ) = ((-(n:ℝ)) / m) * b := by rw [mul_div_right_comm]
    rw [h, GE_mul_nat]
  simp only [hterm]
  by_cases hd : m ∣ n
  · rw [GE_neg_div_eq_one_iff m n hm |>.mpr hd, if_pos hd]
    simp
  · have hζ1 : GE (-(n:ℝ) / m) ≠ 1 := fun h => hd (GE_neg_div_eq_one_iff m n hm |>.mp h)
    have hζm : GE (-(n:ℝ) / m) ^ m = 1 := by
      have h : (((-(n:ℝ)) / m) * m : ℝ) = (-(n:ℝ)) := by field_simp
      have hn1 : GE (-(n:ℝ)) = 1 := by
        rw [GE_neg, GE_nat_eq_one, inv_one]
      rw [← GE_mul_nat, h, hn1]
    rw [if_neg hd, geom_sum_eq hζ1 m, hζm]
    simp

/-- The Ramanujan sum `c_q(n) = ∑_{(a,q)=1} e(-na/q)`. -/
noncomputable def csum (q n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), GE (-(n:ℝ) * a / q)

/-- Möbius sum over the divisors of `g` is the coprimality indicator. -/
lemma sum_moebius_divisors_eq_indicator (g : ℕ) (hg : 0 < g) :
    (∑ d ∈ Nat.divisors g, (ArithmeticFunction.moebius d : ℂ)) = if g = 1 then 1 else 0 := by
  by_cases h1 : g = 1
  · subst h1
    rw [if_pos rfl, Nat.divisors_one, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, Int.cast_one]
  · rw [if_neg h1]
    have hne : Nat.primeFactors g ≠ ∅ := by
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with h0 | h1'
      · exact hg.ne' h0
      · exact h1 h1'
    have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
      (f := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
      (ArithmeticFunction.isMultiplicative_zeta.natCast) (n := g) (by positivity)
    simp only [ArithmeticFunction.natCoe_apply] at h
    have hz : ∀ d : ℕ, 0 < d → ((ArithmeticFunction.zeta d : ℕ) : ℂ) = 1 := by
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne hd.ne', Nat.cast_one]
    rw [Finset.sum_congr rfl (fun d hd => by
      rw [hz d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hg), mul_one])] at h
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [← h, Finset.prod_eq_zero hp (by rw [hz p (Nat.mem_primeFactors.mp hp).1.pos, sub_self])]

/-- Möbius expansion of the Ramanujan sum into complete character sums. -/
lemma csum_eq_moebius (q n : ℕ) (hq : 0 < q) :
    csum q n
      = ∑ d ∈ Nat.divisors q, (ArithmeticFunction.moebius d : ℂ)
          * (if (q/d:ℕ) ∣ n then ((q/d:ℕ):ℂ) else 0) := by
  have hcop : ∀ a : ℕ, (Nat.gcd a q).divisors = (Nat.divisors q).filter (fun d => d ∣ a) := by
    intro a
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro h
      have h2 := Nat.dvd_gcd_iff.mp h.1
      exact ⟨⟨h2.2, hq.ne'⟩, h2.1⟩
    · intro h
      exact ⟨Nat.dvd_gcd h.2 h.1.1, Nat.gcd_pos_of_pos_right a hq |>.ne'⟩
  have hind : ∀ a : ℕ, (if Nat.Coprime a q then (1:ℂ) else 0)
      = ∑ d ∈ (Nat.gcd a q).divisors, (ArithmeticFunction.moebius d : ℂ) := by
    intro a
    by_cases hc : Nat.Coprime a q
    · rw [if_pos hc, sum_moebius_divisors_eq_indicator (Nat.gcd a q)
        (Nat.gcd_pos_of_pos_right a hq), if_pos (Nat.coprime_iff_gcd_eq_one.mp hc)]
    · rw [if_neg hc, sum_moebius_divisors_eq_indicator (Nat.gcd a q)
        (Nat.gcd_pos_of_pos_right a hq),
        if_neg (fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1))]
  have hmul : ∀ a : ℕ, (if Nat.Coprime a q then GE (-(n:ℝ) * a / q) else 0)
      = (∑ d ∈ (Nat.gcd a q).divisors, (ArithmeticFunction.moebius d : ℂ))
          * GE (-(n:ℝ) * a / q) := by
    intro a
    by_cases hc : Nat.Coprime a q
    · rw [if_pos hc, sum_moebius_divisors_eq_indicator (Nat.gcd a q)
        (Nat.gcd_pos_of_pos_right a hq), if_pos (Nat.coprime_iff_gcd_eq_one.mp hc), one_mul]
    · rw [if_neg hc, sum_moebius_divisors_eq_indicator (Nat.gcd a q)
        (Nat.gcd_pos_of_pos_right a hq),
        if_neg (fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1)), zero_mul]
  have hreidx : ∀ d : ℕ, d ∣ q →
      (∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), GE (-(n:ℝ) * a / q))
        = ∑ b ∈ Finset.range (q/d), GE (-(n:ℝ) * b / ((q/d : ℕ) : ℝ)) := by
    intro d hd
    have hd0 : d ≠ 0 := fun h => hq.ne' (by rw [h] at hd; exact Nat.zero_dvd.mp hd)
    have hd0' : 0 < d := Nat.pos_of_dvd_of_pos hd hq
    have hinj : Set.InjOn (fun b => d * b) ↑(Finset.range (q/d)) := by
      intro x _ y _ h
      have h' : d * x = d * y := h
      exact Nat.eq_of_mul_eq_mul_left hd0' h'
    have hsummand : ∀ x : ℕ,
        GE (-(n:ℝ) * ((d * x : ℕ) : ℝ) / q) = GE (-(n:ℝ) * x / ((q/d : ℕ) : ℝ)) := by
      intro x
      have hq0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hqz : ((q:ℝ) / d) ≠ 0 := div_ne_zero hq0 (Nat.cast_ne_zero.mpr hd0)
      have hcd : ((q/d : ℕ) : ℝ) = (q:ℝ) / (d:ℝ) := Nat.cast_div hd (Nat.cast_ne_zero.mpr hd0)
      have halg : (-(n:ℝ) * ((d:ℝ) * (x:ℝ)) / q) = (-(n:ℝ) * (x:ℝ) / ((q/d : ℕ) : ℝ)) := by
        rw [hcd, div_div_eq_mul_div]
        ring
      rw [Nat.cast_mul, halg]
    have hset : (Finset.range q).filter (fun a => d ∣ a)
        = (Finset.range (q/d)).image (fun b => d * b) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro h
        exact ⟨a / d, by rw [Finset.mem_range, Nat.div_lt_div_right hd0 hd]; exact h.1,
          Nat.mul_div_cancel' h.2⟩
      · rintro ⟨b, hb1, hb2⟩
        have hb2' : d * b = a := hb2
        have hb1' : b < q / d := by rwa [Finset.mem_range] at hb1
        refine ⟨?_, ?_⟩
        · rw [← hb2']
          have h1 : d * b < d * (q / d) := (Nat.mul_lt_mul_left hd0').mpr hb1'
          rwa [Nat.mul_div_cancel' hd] at h1
        · rw [← hb2']
          exact ⟨b, rfl⟩
    rw [hset, Finset.sum_image hinj, Finset.sum_congr rfl (fun x _ => hsummand x)]
  rw [csum, Finset.sum_filter, Finset.sum_congr rfl (fun a _ => hmul a)]
  simp only [hcop]
  simp only [Finset.sum_mul]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun d hd => by
    rw [hreidx d (Nat.dvd_of_mem_divisors hd), complete_char_sum_neg (q/d) n
      (Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors hd) hq))])]

/-- The reciprocal identity function on `ℕ`, as a multiplicative arithmetic function into `ℂ`. -/
private noncomputable def invId : ArithmeticFunction ℂ := ⟨fun d => ((d : ℕ) : ℂ)⁻¹, by
  rw [Nat.cast_zero, inv_zero]⟩

private lemma isMultiplicative_invId : invId.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn _ => ?_⟩
  · simp only [invId, ArithmeticFunction.coe_mk, Nat.cast_one, inv_one]
  · simp only [invId, ArithmeticFunction.coe_mk]
    rw [Nat.cast_mul, mul_inv (m:ℂ) (n:ℂ)]

/-- Möbius inversion of the totient: `∑_{d ∣ g} μ(d) · (g/d) = φ(g)`. -/
lemma sum_moebius_mul_div_eq_totient (g : ℕ) (hg : 0 < g) (hsq : Squarefree g) :
    ∑ d ∈ Nat.divisors g, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (((g/d : ℕ) : ℂ))
      = ((Nat.totient g : ℕ) : ℂ) := by
  classical
  have hrec := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    (f := invId) isMultiplicative_invId (n := g) hg.ne'
  simp only [invId, ArithmeticFunction.coe_mk] at hrec
  have hcast : ∀ d ∈ Nat.divisors g, ((g/d : ℕ) : ℂ) = (g:ℂ)/(d:ℂ) := fun d hd =>
    Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hg)))
  have hpt : ∀ d ∈ Nat.divisors g, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((g:ℂ)/(d:ℂ))
      = (g:ℂ) * (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d:ℂ)⁻¹)) := fun d hd => by
    field_simp
  rw [Finset.sum_congr rfl (fun d hd => by rw [hcast d hd, hpt d hd]), ← Finset.mul_sum]
  rw [← hrec]
  have hsq0 : (g:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hp1 : ∏ p ∈ g.primeFactors, (1 - (p:ℂ)⁻¹)
      = (∏ p ∈ g.primeFactors, ((p:ℂ) - 1)) / ∏ p ∈ g.primeFactors, ((p:ℕ):ℂ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_primeFactors hp))
    field_simp
  have hden : ∏ p ∈ g.primeFactors, ((p:ℕ):ℂ) = (g:ℂ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hphi : (Nat.totient g : ℕ) = ∏ p ∈ g.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self hg, one_mul]
  rw [hp1, hden, hphi, Nat.cast_prod, mul_comm (g:ℂ), div_mul_cancel₀ _ hsq0]
  have hfin : ∀ p ∈ g.primeFactors, (((p:ℕ):ℂ) - 1) = ((p - 1 : ℕ) : ℂ) := fun p hp =>
    (Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_mem_primeFactors hp))).symm
  exact Finset.prod_congr rfl hfin


section RamanujanMoment


/-- The totient as an arithmetic function over `ℂ`. -/
noncomputable def phiC : ArithmeticFunction ℂ := ⟨fun n => (Nat.totient n : ℂ), by simp⟩

/-- The identity as an arithmetic function over `ℂ`. -/
noncomputable def idC : ArithmeticFunction ℂ := ⟨fun n => (n : ℂ), by simp⟩

@[simp] theorem phiC_apply (n : ℕ) : phiC n = (Nat.totient n : ℂ) := rfl

@[simp] theorem idC_apply (n : ℕ) : idC n = (n : ℂ) := rfl

/-- Möbius function over `ℂ`. -/
noncomputable abbrev muC : ArithmeticFunction ℂ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-- Zeta function over `ℂ`. -/
noncomputable abbrev zetaC : ArithmeticFunction ℂ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

/-- `ζ ⋆ φ = id` (the sum of totients over divisors is the identity). -/
theorem zeta_mul_phiC : zetaC * phiC = idC := by
  ext n
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  simp only [phiC_apply, idC_apply]
  exact_mod_cast Nat.sum_totient n

/-- `μ ⋆ id = φ` (Möbius inversion of the identity). -/
theorem moebius_mul_idC : muC * idC = phiC := by
  have h1 : zetaC * phiC = idC := zeta_mul_phiC
  have h2 : muC * zetaC = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  rw [← h1, ← mul_assoc, h2, one_mul]

/-- The φ–Möbius identity: `φ(q) = ∑_{d|q} μ(d)·(q/d)`. -/
theorem phi_eq_sum_moebius (q : ℕ) (hq : 0 < q) :
    (Nat.totient q : ℂ)
      = ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q / d : ℕ) : ℂ) := by
  have hq := congrArg (fun F : ArithmeticFunction ℂ => F q) moebius_mul_idC
  simp only [muC, ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply, idC_apply, phiC_apply] at hq
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℂ) * ((b : ℕ) : ℂ))] at hq
  exact hq.symm

/-- Twice the sum of the first `d` naturals is `d·(d-1)`. -/
theorem sum_range_double (d : ℕ) : ∑ k ∈ Finset.range d, (k:ℂ) * 2 = (d:ℂ) * ((d:ℂ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum of the first `d` naturals in `ℂ`. -/
theorem sum_range_id_cast (d : ℕ) : ∑ k ∈ Finset.range d, (k:ℂ) = ((d:ℂ) * ((d:ℂ) - 1)) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    push_cast
    ring

/-- Sum of `r < m·d` over the multiples of `m`. -/
theorem sum_range_filter_dvd (m d : ℕ) (hm : 0 < m) :
    ∑ r ∈ (Finset.range (m * d)).filter (fun r => m ∣ r), (r:ℂ)
      = (m:ℂ) * ∑ k ∈ Finset.range d, (k:ℂ) := by
  have hset : (Finset.range (m * d)).filter (fun r => m ∣ r)
      = (Finset.range d).image (fun k => k * m) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, hdvd⟩
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_, ?_⟩
      · exact Nat.lt_of_mul_lt_mul_left (show m * c < m * d from by rw [← hc]; exact hr)
      · exact (Nat.mul_comm c m).trans hc.symm
    · rintro ⟨t, ht1, ht2⟩
      refine ⟨?_, ?_⟩
      · rw [← ht2, Nat.mul_comm t m]
        exact Nat.mul_lt_mul_of_pos_left ht1 hm
      · rw [← ht2]
        exact Nat.dvd_mul_left m t
  rw [hset, Finset.sum_image (fun t1 _ t2 _ h => Nat.eq_of_mul_eq_mul_right hm h)]
  simp only [Finset.mul_sum, Finset.sum_mul, Nat.cast_mul, mul_comm]

/-- **Ramanujan-sum moment identity** (hehehe3410, discussion #3806): for `q ≥ 2`,
`∑_{r<q} r·c_q(r) = −q·φ(q)/2`. -/
theorem ramanujan_moment (q : ℕ) (hq : 2 ≤ q) :
    ∑ r ∈ Finset.range q, (r:ℂ) * csum q r = -(q:ℂ) * ((Nat.totient q : ℕ) : ℂ) / 2 := by
  classical
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le 1) hq
  have hq1 : q ≠ 1 := by omega
  have h1 : ∑ r ∈ Finset.range q, (r:ℂ) * csum q r
      = ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q/d:ℕ):ℂ)
          * ∑ r ∈ (Finset.range q).filter (fun r => (q/d:ℕ) ∣ r), (r:ℂ) := by
    have hex : ∀ r ∈ Finset.range q, (r:ℂ) * csum q r
        = ∑ d ∈ Nat.divisors q, (r:ℂ) * (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            (if (q/d:ℕ) ∣ r then ((q/d:ℕ):ℂ) else 0)) := by
      intro r _
      rw [csum_eq_moebius q r hq0, Finset.mul_sum]
    rw [Finset.sum_congr rfl hex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hfactor : ∀ r ∈ Finset.range q,
        (r:ℂ) * (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (if (q/d:ℕ) ∣ r then ((q/d:ℕ):ℂ) else 0))
        = ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q/d:ℕ):ℂ) *
          (if (q/d:ℕ) ∣ r then (r:ℂ) else 0) := by
      intro r _
      by_cases h : (q/d:ℕ) ∣ r
      · rw [if_pos h, if_pos h]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← Finset.sum_filter]
  have h2 : ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q/d:ℕ):ℂ)
        * ∑ r ∈ (Finset.range q).filter (fun r => (q/d:ℕ) ∣ r), (r:ℂ)
      = ∑ d ∈ Nat.divisors q, ((q:ℂ)/2) *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q:ℂ) - ((q/d:ℕ):ℂ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hposm : 0 < (q/d:ℕ) :=
      Nat.div_pos (Nat.le_of_dvd hq0 hdvd) (Nat.pos_of_dvd_of_pos hdvd hq0)
    have hcd : ((q/d:ℕ):ℂ) * (d:ℂ) = (q:ℂ) := by
      rw [← Nat.cast_mul, Nat.mul_comm (q/d:ℕ) d, Nat.mul_div_cancel' hdvd]
    have hcdd : ((q/d:ℕ):ℂ) * ((d:ℂ) - 1) = (q:ℂ) - ((q/d:ℕ):ℂ) := by
      rw [mul_sub, mul_one, hcd]
    have key : ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q/d:ℕ):ℂ) *
        (((q/d:ℕ):ℂ) * ((d:ℂ) * ((d:ℂ) - 1)))
      = (q:ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q:ℂ) - ((q/d:ℕ):ℂ)) := by
      calc ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q/d:ℕ):ℂ) *
              (((q/d:ℕ):ℂ) * ((d:ℂ) * ((d:ℂ)-1)))
          = ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (((q/d:ℕ):ℂ) * (d:ℂ)) *
              (((q/d:ℕ):ℂ) * ((d:ℂ)-1)) := by ring
        _ = ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (q:ℂ) * ((q:ℂ) - ((q/d:ℕ):ℂ)) := by
              rw [hcd, hcdd]
        _ = (q:ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q:ℂ) - ((q/d:ℕ):ℂ)) := by ring
    have hrange : Finset.range q = Finset.range ((q/d:ℕ) * d) := by
      rw [Nat.mul_comm, Nat.mul_div_cancel' hdvd]
    rw [hrange, sum_range_filter_dvd (q/d) d hposm, sum_range_id_cast d,
      mul_div_assoc', mul_div_assoc', key, div_mul_eq_mul_div, mul_assoc]
  rw [h1, h2, ← Finset.mul_sum]
  have hsplit : ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ((q:ℂ) - ((q/d:ℕ):ℂ))
      = (q:ℂ) * ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
        - ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q/d:ℕ):ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    ring
  rw [hsplit, sum_moebius_divisors_eq_indicator q hq0, if_neg hq1, phi_eq_sum_moebius q hq0,
    mul_zero, zero_sub]
  simp only [div_eq_inv_mul]
  ring

end RamanujanMoment


section SincLinear

/-- **First-order (cubic) linearization of the paired-annulus sinc kernel.**
For `j ≠ 0` the annulus kernel factor
`sinc(j) = [sin(2πjH) − sin(2πjh)]/(πj)` differs from its `j = 0` value `2(H−h)`
by at most `(4π²/3)·j²·(H³+h³)`. This is the linear-band estimate that makes the
even-j main term explicit (regime (a) of `even_part_bound`): on the band
`2π|j|H ≤ 1/4` the kernel is within `O(j²H³)` of its leading value, so the
leading term is extracted with the Ramanujan linear-moment identity and the
remainder is `o(n)`. -/
theorem sinc_linearization (j : ℤ) (h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) (hj : j ≠ 0) :
    |((Real.sin (2*Real.pi*(j:ℝ)*H) - Real.sin (2*Real.pi*(j:ℝ)*h)) / (Real.pi*(j:ℝ)))
      - 2*(H - h)|
      ≤ (4 * Real.pi^2 / 3) * ((j:ℝ)^2) * (H^3 + h^3) := by
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hppi : (0:ℝ) < Real.pi := Real.pi_pos
  have hH0 : 0 ≤ H := hh.trans hH
  have hden : (0:ℝ) < Real.pi * abs (j:ℝ) := mul_pos hppi (abs_pos.mpr hj0)
  have habsden : abs (Real.pi * (j:ℝ)) = Real.pi * abs (j:ℝ) := by
    rw [abs_mul, abs_of_pos hppi]
  have hstep : ((Real.sin (2*Real.pi*(j:ℝ)*H) - Real.sin (2*Real.pi*(j:ℝ)*h))
      / (Real.pi*(j:ℝ))) - 2*(H-h)
      = ((2*Real.pi*(j:ℝ)*h - Real.sin (2*Real.pi*(j:ℝ)*h))
         - (2*Real.pi*(j:ℝ)*H - Real.sin (2*Real.pi*(j:ℝ)*H))) / (Real.pi*(j:ℝ)) := by
    field_simp [hppi.ne, hj0]; ring
  rw [hstep, abs_div, habsden]
  refine (div_le_iff₀ hden).mpr ?_
  rw [← sq_abs (j:ℝ)]
  have h1 : abs (2*Real.pi*(j:ℝ)*H - Real.sin (2*Real.pi*(j:ℝ)*H))
      ≤ (2*Real.pi*abs (j:ℝ)*H)^3/6 := by
    have t := abs_sub_sin_le (2*Real.pi*(j:ℝ)*H)
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos),
      abs_of_nonneg hH0] at t
    exact t
  have h2 : abs (2*Real.pi*(j:ℝ)*h - Real.sin (2*Real.pi*(j:ℝ)*h))
      ≤ (2*Real.pi*abs (j:ℝ)*h)^3/6 := by
    have t := abs_sub_sin_le (2*Real.pi*(j:ℝ)*h)
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos),
      abs_of_nonneg hh] at t
    exact t
  calc abs ((2*Real.pi*(j:ℝ)*h - Real.sin (2*Real.pi*(j:ℝ)*h))
        - (2*Real.pi*(j:ℝ)*H - Real.sin (2*Real.pi*(j:ℝ)*H)))
      ≤ abs (2*Real.pi*(j:ℝ)*h - Real.sin (2*Real.pi*(j:ℝ)*h))
        + abs (2*Real.pi*(j:ℝ)*H - Real.sin (2*Real.pi*(j:ℝ)*H)) :=
        abs_sub _ _
    _ ≤ (2*Real.pi*abs (j:ℝ)*h)^3/6 + (2*Real.pi*abs (j:ℝ)*H)^3/6 :=
        add_le_add h2 h1
    _ = (4*Real.pi^2/3)*(abs (j:ℝ))^2*(H^3+h^3) * (Real.pi*abs (j:ℝ)) := by
        ring

end SincLinear
/-- Squarefree evaluation of the Ramanujan sum: `c_q(n) = μ(q/(q,n)) · φ((q,n))`. -/
lemma csum_eq_moebius_totient (q n : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    csum q n
      = ((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℂ)
          * ((Nat.totient (Nat.gcd q n) : ℕ) : ℂ) := by
  classical
  set g := Nat.gcd q n with hgdef
  have hg : 0 < g := by rw [hgdef, Nat.gcd_comm]; exact Nat.gcd_pos_of_pos_right n hq
  have hgq : g ∣ q := by rw [hgdef]; exact Nat.gcd_dvd_left q n
  have hgsq : Squarefree g := by
    rw [hgdef]; exact Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left q n) hsq
  have hcqg : Nat.Coprime (q / g) g :=
    Nat.coprime_of_squarefree_mul (by rw [Nat.mul_comm, Nat.mul_div_cancel' hgq]; exact hsq)
  rw [csum_eq_moebius q n hq]
  have hcond : ∀ d ∈ Nat.divisors q, ((q/d : ℕ) ∣ n) ↔ ((q/d : ℕ) ∣ g) := by
    intro d hd
    refine ⟨fun h => Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)) h,
      fun h => Nat.dvd_trans h (Nat.gcd_dvd_right q n)⟩
  have hstep : ∀ d ∈ Nat.divisors q, (ArithmeticFunction.moebius d : ℂ)
      * (if (q/d:ℕ) ∣ n then ((q/d:ℕ):ℂ) else 0)
      = (ArithmeticFunction.moebius d : ℂ)
      * (if (q/d:ℕ) ∣ g then ((q/d:ℕ):ℂ) else 0) := fun d hd => by
    simp only [hcond d hd]
  rw [Finset.sum_congr rfl hstep]
  simp only [mul_ite_zero, ← Finset.sum_filter]
  have hset : (Nat.divisors q).filter (fun d => (q/d : ℕ) ∣ g)
      = (Nat.divisors g).image (fun e => q / e) := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · intro ⟨hdq, hdg⟩
      refine ⟨q / d, Nat.mem_divisors.mpr ⟨hdg, hg.ne'⟩, Nat.div_div_self hdq.1 hq.ne'⟩
    · rintro ⟨e, he, hde⟩
      obtain ⟨heg, _⟩ := Nat.mem_divisors.mp he
      have heq : e ∣ q := Nat.dvd_trans heg hgq
      refine ⟨?_, ?_⟩
      · rw [← hde]
        exact ⟨Nat.div_dvd_of_dvd heq, hq.ne'⟩
      · rw [← hde, Nat.div_div_self heq hq.ne']
        exact heg
  rw [hset, Finset.sum_image (fun e he f hf h => by
    rw [← Nat.div_div_self (Nat.dvd_trans (Nat.dvd_of_mem_divisors he) hgq) hq.ne', h,
      Nat.div_div_self (Nat.dvd_trans (Nat.dvd_of_mem_divisors hf) hgq) hq.ne'])]
  rw [Finset.sum_congr rfl (fun e he => by
    rw [Nat.div_div_self (Nat.dvd_trans (Nat.dvd_of_mem_divisors he) hgq) hq.ne'])]
  -- Reindex `e = g/d` and split `μ(q/e) = μ(q/g) · μ(d)`.
  have hset2 : Nat.divisors g = (Nat.divisors g).image (fun d => g / d) := by
    ext e
    rw [Nat.mem_divisors, Finset.mem_image]
    constructor
    · intro he
      refine ⟨g / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he.1, he.2⟩,
        Nat.div_div_self he.1 he.2⟩
    · rintro ⟨d, hd, hde⟩
      obtain ⟨hdg, hne⟩ := Nat.mem_divisors.mp hd
      rw [← hde]
      exact ⟨Nat.div_dvd_of_dvd hdg, hne⟩
  rw [hset2, Finset.sum_image (fun d hd f hf h => by
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hg.ne', h,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hf) hg.ne'])]
  have hsplit : ∀ d ∈ Nat.divisors g, (ArithmeticFunction.moebius (q / (g / d)) : ℂ)
      * (((g/d:ℕ):ℂ))
      = (ArithmeticFunction.moebius (q / g) : ℂ)
        * ((ArithmeticFunction.moebius d : ℂ) * (((g/d:ℕ):ℂ))) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hq2 : q = ((q / g) * d) * (g / d) := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel' hdg, Nat.mul_comm (q / g) g,
        Nat.mul_div_cancel' hgq]
    have hqs : q / (g / d) = (q / g) * d :=
      Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdg) hg) hq2
    rw [hqs, ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius
      (Nat.coprime_iff_gcd_eq_one.mp (hcqg.coprime_dvd_right hdg)), Int.cast_mul, mul_assoc]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum,
    ← sum_moebius_mul_div_eq_totient g hg hgsq]

/-- Coprime evaluation of the Ramanujan sum: `c_q(a) = μ(q)` when `(a,q) = 1`. -/
lemma csum_of_coprime (q a : ℕ) (hq : 0 < q) (hsq : Squarefree q) (hcop : Nat.Coprime a q) :
    csum q a = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [csum_eq_moebius_totient q a hq hsq, Nat.gcd_comm, Nat.coprime_iff_gcd_eq_one.mp hcop,
    Nat.div_one, Nat.totient_one, Nat.cast_one, mul_one]

/-- The reduced-residue identity `∑_{(a,q)=1} c_q(a)²·e(-na/q) = c_q(n)` for squarefree `q`,
combining the singular-series weights with the Ramanujan sum. -/
lemma csum_reduced_sq_sum (q n : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (csum q a) ^ 2 * GE (-(n:ℝ) * a / q) = csum q n := by
  have hconst : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (csum q a) ^ 2 * GE (-(n:ℝ) * a / q) = GE (-(n:ℝ) * a / q) := by
    intro a ha
    have hcop := (Finset.mem_filter.mp ha).2
    rw [csum_of_coprime q a hq hsq hcop, ← Int.cast_pow,
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq, Int.cast_one, one_mul]
  rw [Finset.sum_congr rfl hconst, csum]

/-- Divisor form of the Ramanujan sum: `c_q(n) = ∑_{d | (q,n)} d · μ(q/d)`. -/
lemma csum_eq_divisor_moebius (q n : ℕ) (hq : 0 < q) :
    csum q n = ∑ d ∈ Nat.divisors (Nat.gcd q n),
      ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) * ((d : ℕ) : ℂ) := by
  classical
  have hg : 0 < Nat.gcd q n := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_pos_of_pos_right n hq
  rw [csum_eq_moebius q n hq]
  have hmap : Nat.divisors q = (Nat.divisors q).image (fun d => q / d) := by
    ext e
    rw [Nat.mem_divisors, Finset.mem_image]
    constructor
    · intro he
      refine ⟨q / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he.1, he.2⟩,
        Nat.div_div_self he.1 he.2⟩
    · rintro ⟨d, hd, hde⟩
      obtain ⟨hdq, hne⟩ := Nat.mem_divisors.mp hd
      rw [← hde]
      exact ⟨Nat.div_dvd_of_dvd hdq, hne⟩
  rw [hmap, Finset.sum_image (fun d hd e he h => by
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne', h,
      Nat.div_div_self (Nat.dvd_of_mem_divisors he) hq.ne'])]
  rw [Finset.sum_congr rfl (fun e he => by
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hq.ne'])]
  simp only [mul_ite_zero, ← Finset.sum_filter]
  have hfil : (Nat.divisors q).filter (fun e => e ∣ n) = Nat.divisors (Nat.gcd q n) := by
    ext e
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨fun h => ⟨Nat.dvd_gcd h.1.1 h.2, hg.ne'⟩, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := Nat.dvd_gcd_iff.mp h.1
    exact ⟨⟨h1, hq.ne'⟩, h2⟩
  rw [hfil]

/-- The Ramanujan sum is an integer, exhibited as an `ℤ`-cast. -/
lemma csum_eq_intCast (q n : ℕ) (hq : 0 < q) :
    csum q n = ((∑ d ∈ Nat.divisors (Nat.gcd q n),
      ArithmeticFunction.moebius (q / d) * (d : ℤ) : ℤ) : ℂ) := by
  rw [csum_eq_divisor_moebius q n hq, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ => (Int.cast_mul _ _).symm

/-- The Ramanujan sum has zero imaginary part. -/
lemma csum_im_eq_zero (q n : ℕ) (hq : 0 < q) : (csum q n).im = 0 := by
  rw [csum_eq_intCast q n hq]
  rfl

/-- For squarefree `q`, the real Ramanujan sum satisfies `c_q(n) ≥ -φ((q,n))`. -/
lemma csum_re_ge_neg_totient (q n : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    -((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) ≤ (csum q n).re := by
  have hg0 : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hq
  have hval : (csum q n).re
      = ((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℝ)
        * ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) := by
    rw [csum_eq_moebius_totient q n hq hsq, Complex.mul_re]
    simp
  have hgsq : Squarefree (q / Nat.gcd q n) :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q n)) hsq
  have hunit : ArithmeticFunction.moebius (q / Nat.gcd q n) = 1
      ∨ ArithmeticFunction.moebius (q / Nat.gcd q n) = -1 :=
    sq_eq_one_iff.mp (ArithmeticFunction.moebius_sq_eq_one_of_squarefree hgsq)
  rw [hval]
  have hφ : 0 ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases hunit with h | h
  · rw [h, Int.cast_one, one_mul]
    linarith
  · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]

open Classical in
/-- Conditional model-sum floor: with nonnegative weights on squarefree moduli, the
weighted Ramanujan model sum is bounded below by minus the mass of its negative part.
Since `|c_q(n)| = φ((q,n))`, bounding that negative part by `ε*n` is precisely the
remaining signed-cancellation problem for the skirt. -/
lemma model_sum_floor_of_neg_bound (s : Finset ℕ) (n : ℕ) (ε : ℝ) (w : ℕ → ℝ)
    (hq : ∀ q ∈ s, 0 < q) (hsq : ∀ q ∈ s, Squarefree q) (hw : ∀ q ∈ s, 0 ≤ w q)
    (hbound : ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) * w q ≤ ε * (n : ℝ)) :
    ∑ q ∈ s, (csum q n).re * w q ≥ -(ε * (n : ℝ)) := by
  classical
  have hdisj : Disjoint (s.filter (fun q => (csum q n).re < 0))
      (s.filter (fun q => ¬((csum q n).re < 0))) :=
    Finset.disjoint_left.mpr fun a ha hb => by
      simp only [Finset.mem_filter] at ha hb
      exact absurd ha.2 hb.2
  have hsplit : ∑ q ∈ s, (csum q n).re * w q
      = ∑ q ∈ s.filter (fun q => (csum q n).re < 0), (csum q n).re * w q
        + ∑ q ∈ s.filter (fun q => ¬((csum q n).re < 0)), (csum q n).re * w q := by
    rw [← Finset.sum_union hdisj, Finset.filter_union_filter_not_eq]
  have hpos : 0 ≤ ∑ q ∈ s.filter (fun q => ¬((csum q n).re < 0)), (csum q n).re * w q :=
    Finset.sum_nonneg fun q hq' => by
      have hq'' : q ∈ s := (Finset.mem_filter.mp hq').1
      exact mul_nonneg (le_of_not_gt (Finset.mem_filter.mp hq').2) (hw q hq'')
  have hfinal : ∑ q ∈ s, (csum q n).re * w q
      ≥ -∑ q ∈ s.filter (fun q => (csum q n).re < 0),
          ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) * w q := by
    rw [hsplit]
    have h1 : ∑ q ∈ s.filter (fun q => (csum q n).re < 0), (csum q n).re * w q
        ≥ ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
            (-((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)) * w q :=
      Finset.sum_le_sum fun q hq' => by
        have hq'' : q ∈ s := (Finset.mem_filter.mp hq').1
        exact mul_le_mul_of_nonneg_right (csum_re_ge_neg_totient q n (hq q hq'') (hsq q hq''))
          (hw q hq'')
    have h2 : ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        (-((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)) * w q
        = -∑ q ∈ s.filter (fun q => (csum q n).re < 0),
            ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) * w q := by
      rw [Finset.sum_congr rfl (fun q _ => neg_mul ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) (w q)),
        Finset.sum_neg_distrib]
    linarith [hpos, h1, h2]
  exact ge_trans hfinal (neg_le_neg hbound)

/-! ### The skirt annulus kernel mass ΔJ(q)

For a reduced denominator `q`, the skirt is the annulus between the core arcs
(radius `Q/(qn)`) and the inner region (radius `Q·n^(1/6)/(qn)`).  Its model
contribution is governed by the kernel mass on that annulus; since
`K_n(β)^2 · e(-nβ) = (sin π(n+1)β / sin πβ)^2 ≥ 0` (`kernel_sq_phase_sin`),
the quantity below is real and nonnegative. -/

/-- The kernel mass on the skirt annulus at denominator `q`: between the core
radius `Q/(qn)` and the inner radius `Q·n^(1/6)/(qn)`. -/
noncomputable def deltaJ (n q : ℕ) : ℝ :=
  GoldbachExplicitModeledMajor.kernelMass n
    ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))
    - GoldbachExplicitModeledMajor.kernelMass n
      ((Qf n:ℝ)/((q:ℝ)*(n:ℝ)))

/-- The inner skirt radius dominates the core radius. -/
lemma deltaJ_radii_mono (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (Qf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) := by
  have hq0 : 0 < (q:ℝ)*(n:ℝ) := mul_pos (by exact_mod_cast hq) (by exact_mod_cast hn)
  have hone : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpow : 1 ≤ (n:ℝ)^(1/6:ℝ) := Real.one_le_rpow hone (by norm_num)
  have hkey : (Qf n:ℝ)/((q:ℝ)*(n:ℝ)) * (n:ℝ)^(1/6:ℝ)
      = (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) := div_mul_eq_mul_div _ _ _
  rw [← hkey]
  exact le_mul_of_one_le_right (div_nonneg (by positivity) hq0.le) hpow

/-- The skirt annulus mass is nonnegative. -/
lemma deltaJ_nonneg (n q : ℕ) : 0 ≤ deltaJ n q := by
  by_cases hn : 0 < n
  · by_cases hq : 0 < q
    · exact sub_nonneg.mpr (GoldbachExplicitModeledMajor.kernelMass_mono
        (div_nonneg (by positivity) (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hn)).le)
        (deltaJ_radii_mono n q hn hq) n)
    · have hq0 : q = 0 := by omega
      subst hq0
      simp only [deltaJ, Nat.cast_zero, zero_mul, div_zero, sub_self, le_refl]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [deltaJ, Nat.cast_zero, Real.zero_rpow (by norm_num : (1/6:ℝ) ≠ 0), mul_zero,
      div_zero, sub_self, le_refl]

/-- The skirt annulus mass is at most a full period's mass. -/
lemma deltaJ_le_card (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (h : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2) :
    deltaJ n q ≤ (n + 1 : ℝ) := by
  have hh : 0 ≤ (Qf n:ℝ)/((q:ℝ)*(n:ℝ)) :=
    div_nonneg (by positivity) (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hn)).le
  exact kernelMass_annulus_le_card n _ _ hh (deltaJ_radii_mono n q hn hq) h

/-- The skirt annulus mass is at most its length times the peak. -/
lemma deltaJ_le_length (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    deltaJ n q ≤ 2 * ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) * ((n+1:ℝ)^2) := by
  have hh : 0 ≤ (Qf n:ℝ)/((q:ℝ)*(n:ℝ)) :=
    div_nonneg (by positivity) (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hn)).le
  exact kernelMass_annulus_le_length n _ _ hh (deltaJ_radii_mono n q hn hq)

/-- The skirt annulus mass decays like the core radius: ΔJ(q) ≤ qn/(2Q). -/
lemma deltaJ_le_decay (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (h : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2) :
    deltaJ n q ≤ (q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) := by
  have hq0 : 0 < (q:ℝ)*(n:ℝ) := mul_pos (by exact_mod_cast hq) (by exact_mod_cast hn)
  have hl : 0 < Nat.log 2 (n+2) := Nat.log_pos (by norm_num) (by omega)
  have hQ0 : 0 < Qf n := by
    unfold Qf
    rw [pow_two]
    exact Nat.mul_pos hl hl
  have hr1 : 0 < (Qf n:ℝ)/((q:ℝ)*(n:ℝ)) := div_pos (by exact_mod_cast hQ0) hq0
  have hconv : 1/(2*((Qf n:ℝ)/((q:ℝ)*(n:ℝ)))) = (q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, one_mul]
  have hkd := kernelMass_le_decay n _ _ hr1 (deltaJ_radii_mono n q hn hq) h
  rwa [hconv] at hkd

/-- The three upper bounds together. -/
theorem deltaJ_le (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (h : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2) :
    deltaJ n q ≤ min ((n+1:ℝ))
      (min (2*((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))*((n+1:ℝ)^2))
        ((q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)))) :=
  le_min (deltaJ_le_card n q hn hq h)
    (le_min (deltaJ_le_length n q hn hq) (deltaJ_le_decay n q hn hq h))

/-- The real part of the Ramanujan sum on a squarefree modulus is
`μ(q/(q,n))·φ((q,n))`. -/
lemma csum_re_eq (q n : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    (csum q n).re
      = ((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℝ)
          * ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) := by
  rw [csum_eq_moebius_totient q n hq hsq]
  simp [Complex.mul_re]

/-- The skirt model-sum floor with the concrete kernel-mass weights:
if the negative part of the weighted Ramanujan sums is at most `εn`, then the
whole skirt model sum is at least `-εn`. -/
lemma model_sum_floor_deltaJ (s : Finset ℕ) (n : ℕ) (ε : ℝ)
    (hq : ∀ q ∈ s, 0 < q) (hsq : ∀ q ∈ s, Squarefree q)
    (hbound : ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2) ≤ ε * (n : ℝ)) :
    ∑ q ∈ s, (csum q n).re * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≥ -(ε * (n : ℝ)) :=
  model_sum_floor_of_neg_bound s n ε (fun q => deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
    hq hsq (fun q _ => div_nonneg (deltaJ_nonneg n q)
      (sq_nonneg ((Nat.totient q : ℕ) : ℝ))) hbound

/-- The negative part of the skirt mass is bounded termwise by the decay bound
`ΔJ(q) ≤ qn/(2Q)`, turning the analytic condition into a purely arithmetic sum. -/
lemma skirt_negMass_le_decay (s : Finset ℕ) (n : ℕ)
    (hq : ∀ q ∈ s, 0 < q) (hn : 0 < n)
    (hr : ∀ q ∈ s, (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2) :
    ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ ∑ q ∈ s, ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * ((q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
  have hl : 0 < Nat.log 2 (n+2) := Nat.log_pos (by norm_num) (by omega)
  have hQ0 : 0 < (Qf n:ℝ) := by
    unfold Qf
    rw [pow_two]
    exact_mod_cast Nat.mul_pos hl hl
  have hnonneg : ∀ q ∈ s, 0 ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
        * ((q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
    intro q hq'
    have hq0 : 0 < q := hq q hq'
    exact mul_nonneg (by positivity : 0 ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ))
      (div_nonneg (div_nonneg (mul_nonneg (by exact_mod_cast hq0.le) (by exact_mod_cast hn.le))
        (mul_nonneg zero_le_two hQ0.le))
        (by positivity : 0 ≤ ((Nat.totient q : ℕ) : ℝ) ^ 2))
  refine (Finset.sum_le_sum fun q hq' => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun q => (csum q n).re < 0) s)
      (fun i hi _ => hnonneg i hi))
  have hq0 : 0 < q := hq q ((Finset.mem_filter.mp hq').1)
  have hrq := hr q ((Finset.mem_filter.mp hq').1)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (deltaJ_le_decay n q hn hq0 hrq)
      (by positivity : 0 ≤ ((Nat.totient q : ℕ) : ℝ) ^ 2))
    (by positivity : 0 ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ))

/-- The filtered arithmetic reduction: the negative part of the skirt mass is
bounded by the decay bound applied **on the negative set only**.  Unlike the
unfiltered `skirt_negMass_le_decay`, this hypothesis stays true for primorial
`n` (where the positive `q ∣ n` terms make the full sum linear in `Q₁`). -/
lemma skirt_negMass_le_decay_filtered (s : Finset ℕ) (n : ℕ)
    (hq : ∀ q ∈ s, 0 < q) (hn : 0 < n)
    (hr : ∀ q ∈ s, (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2) :
    ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * ((q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
  refine Finset.sum_le_sum fun q hq' => ?_
  have hq0 : 0 < q := hq q ((Finset.mem_filter.mp hq').1)
  have hrq := hr q ((Finset.mem_filter.mp hq').1)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (deltaJ_le_decay n q hn hq0 hrq)
      (by positivity : 0 ≤ ((Nat.totient q : ℕ) : ℝ) ^ 2))
    (by positivity : 0 ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ))

/-- The sharp conditional skirt floor: if the **negative-set** arithmetic sum
`Σ_{q∈s, c_q(n)<0} φ((q,n))·qn/(2Q·φ(q)²)` is at most `εn`, then the skirt
model sum is at least `−εn`.  This is the primorial-compatible interface. -/
lemma model_sum_floor_of_neg_arith_bound (s : Finset ℕ) (n : ℕ) (ε : ℝ)
    (hq : ∀ q ∈ s, 0 < q) (hsq : ∀ q ∈ s, Squarefree q) (hn : 0 < n)
    (hr : ∀ q ∈ s, (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2)
    (hbound : ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * ((q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ ε * (n : ℝ)) :
    ∑ q ∈ s, (csum q n).re * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≥ -(ε * (n : ℝ)) :=
  model_sum_floor_deltaJ s n ε hq hsq
    ((skirt_negMass_le_decay_filtered s n hq hn hr).trans hbound)

/-! ### Uniform T₁-type estimates for the inner band

For the inner band the moduli are small (`q ≤ Q₁(n) ≈ n^{1/3}`), so the whole
band can be taken as `s = Finset.Icc 1 (Q1f n)`.  On this band every modulus is
squarefree, and `Re c_q(n) = μ(q/(q,n))·φ((q,n))`.  For the *model* sum the
decisive point is the cancellation of the Möbius factor over the band: the main
term `Σ_{q≤Q₁} μ(q)·φ(q)·ΔJ(q)/φ(q)²` is controlled by the absolutely convergent
`1/φ²` weight (bounded by the tail lemma below), while the correction is
supported where a prime of `q` divides `n`.

The uniform estimate below isolates the arithmetic core: the signed sum over the
band is bounded by the **absolutely convergent** `1/φ²` weight times the uniform
`ΔJ` cap.  The remaining analytic step — replacing `ΔJ(q)` by its uniform bounds
and taking `n → ∞` — is the `o(1)` conclusion of the T₁ programme.
-/

/-- Band split of the Ramanujan real part on the inner band: the signed weight
`Re c_q(n)/φ(q)²` is bounded in absolute value by `1/φ((q,n))·(1/φ(q) + ...)`;
concretely `|Re c_q(n)| ≤ φ((q,n))` (since `|μ| ≤ 1`), and for squarefree `q`
with `(q,n) = 1` it is exactly `|μ(q)| = 1`. -/
lemma abs_csum_re_le_totient_gcd (q n : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    |(csum q n).re| ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) := by
  have hgsq : Squarefree (q / Nat.gcd q n) :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q n)) hsq
  have hunit : |((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℝ)| = 1 := by
    have h := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hgsq
    exact_mod_cast h
  have habs : |(csum q n).re|
      = |((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℝ)|
        * ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) := by
    rw [csum_re_eq q n hq hsq, abs_mul]
    congr 1
    exact abs_of_nonneg (Nat.cast_nonneg (Nat.totient (Nat.gcd q n)))
  rw [habs, hunit, one_mul]

/-- The negative part of the skirt mass is at most `(n+1)` times the purely
arithmetic sum `Σ_{q∈s} φ((q,n))/φ(q)²` (card bound `ΔJ(q) ≤ n+1`).  For the
floor it suffices that the filtered version of this arithmetic sum be `o(1)`. -/
lemma skirt_negMass_le_card (s : Finset ℕ) (n : ℕ)
    (hq : ∀ q ∈ s, 0 < q) (hn : 0 < n)
    (hr : ∀ q ∈ s, (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2) :
    ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ (n + 1 : ℝ)
        * ∑ q ∈ s, ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
            / ((Nat.totient q : ℕ) : ℝ) ^ 2 := by
  have hstep1 : ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
      ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
        * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
      (n + 1 : ℝ) * (((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
        / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun q hq' => ?_
    have hq0 : 0 < q := hq q ((Finset.mem_filter.mp hq').1)
    have hrq := hr q ((Finset.mem_filter.mp hq').1)
    have hA : deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2
        ≤ (n + 1 : ℝ) / ((Nat.totient q : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (deltaJ_le_card n q hn hq0 hrq)
        (by positivity : 0 ≤ ((Nat.totient q : ℕ) : ℝ) ^ 2)
    calc ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
        ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * ((n + 1 : ℝ) / ((Nat.totient q : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ))
      _ = (n + 1 : ℝ) * (((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
        rw [mul_comm, div_mul_eq_mul_div, mul_div_assoc']
  have hstep2 : (n + 1 : ℝ) * ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
      (((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ (n + 1 : ℝ) * ∑ q ∈ s, (((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
        / ((Nat.totient q : ℕ) : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun q => (csum q n).re < 0) s)
        (fun i hi _ => div_nonneg (by positivity : 0 ≤ ((Nat.totient (Nat.gcd i n) : ℕ) : ℝ))
          (by positivity : 0 ≤ ((Nat.totient i : ℕ) : ℝ) ^ 2)))
      (by positivity : 0 ≤ (n + 1 : ℝ))
  have hstep3 : ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
      (n + 1 : ℝ) * (((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
        / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≤ (n + 1 : ℝ) * ∑ q ∈ s.filter (fun q => (csum q n).re < 0),
        (((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) / ((Nat.totient q : ℕ) : ℝ) ^ 2) :=
    (Finset.mul_sum (s.filter (fun q => (csum q n).re < 0))
      (fun q => ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ) / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      (n + 1 : ℝ)).symm.le
  exact hstep1.trans (hstep3.trans hstep2)

/-- End-to-end conditional skirt floor: a purely arithmetic bound on the
negative-part sum implies the model-sum floor. -/
lemma model_sum_floor_of_arith_bound (s : Finset ℕ) (n : ℕ) (ε : ℝ)
    (hq : ∀ q ∈ s, 0 < q) (hsq : ∀ q ∈ s, Squarefree q) (hn : 0 < n)
    (hr : ∀ q ∈ s, (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2)
    (hbound : ∑ q ∈ s, ((Nat.totient (Nat.gcd q n) : ℕ) : ℝ)
          * ((q:ℝ)*(n:ℝ)/(2*(Qf n:ℝ)) / ((Nat.totient q : ℕ) : ℝ) ^ 2) ≤ ε * (n : ℝ)) :
    ∑ q ∈ s, (csum q n).re * (deltaJ n q / ((Nat.totient q : ℕ) : ℝ) ^ 2)
      ≥ -(ε * (n : ℝ)) :=
  model_sum_floor_deltaJ s n ε hq hsq ((skirt_negMass_le_decay s n hq hn hr).trans hbound)

/-- Pointwise equality of the squared kernel modulus with the signed integrand:
`|K_n(β)|² = K_n(β)²·e(-nβ) = (sin π(n+1)β / sin πβ)²`.  Hence the skirt mass
`deltaJ` is exactly the integral of the signed model integrand off the integers. -/
lemma kernel_norm_sq_eq_sin (n : ℕ) (β : ℝ) (hβ : Real.sin (Real.pi * β) ≠ 0) :
    ‖GoldbachExplicitModeledMajor.kernel n β‖ ^ 2
      = (Real.sin (Real.pi * ((n:ℝ) + 1) * β) / Real.sin (Real.pi * β)) ^ 2 := by
  have h1 := kernel_sq_phase_sin n β hβ
  have hphase : ‖GoldbachExplicitModeledMajor.phase (-(n:ℝ) * β)‖ = 1 := by
    rw [phase_eq_GE]
    exact norm_GE (-(n:ℝ) * β)
  have h2 : ‖GoldbachExplicitModeledMajor.kernel n β‖ ^ 2
      = ‖GoldbachExplicitModeledMajor.kernel n β ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * β)‖ := by
    rw [norm_mul, norm_pow, hphase, mul_one]
  rw [h2, h1, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow (Real.sin
    (Real.pi * ((n:ℝ) + 1) * β) / Real.sin (Real.pi * β)) 2, abs_eq_self.mpr (sq_nonneg _)]

set_option maxHeartbeats 8000000 in
/-- Refinement of the kernel-mass difference away from the origin:
`M(1/2) - M(b) = cot(πb)/π + O(1/(n·sin²(πb)))`, uniformly for `0 < b ≤ 1/2`. -/
lemma kernelMass_complement (n : ℕ) (b : ℝ) (hb0 : 0 < b) (hb : b ≤ 1/2) :
    |(GoldbachExplicitModeledMajor.kernelMass n (1/2) - GoldbachExplicitModeledMajor.kernelMass n b)
      - Real.cos (Real.pi * b) / (Real.pi * Real.sin (Real.pi * b))|
      ≤ 1 / (Real.pi * ((n:ℝ) + 1) * Real.sin (Real.pi * b) ^ 2) := by
  set ω : ℝ := 2 * Real.pi * ((n:ℝ) + 1) with hω
  have hπ : (0:ℝ) < Real.pi := Real.pi_pos
  have hsplit : GoldbachExplicitModeledMajor.kernelMass n (1/2)
      - GoldbachExplicitModeledMajor.kernelMass n b
      = 2 * ∫ x in b..(1/2:ℝ), ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2 := by
    have h := kernelMass_add_interval n b (1/2) (le_of_lt hb0) hb
    linarith [h]
  have hsinpos : ∀ x ∈ Set.uIcc b (1/2:ℝ), Real.sin (Real.pi * x) ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    have hx1 : 0 < x := by linarith [(Set.mem_Icc.mp hx).1, hb0]
    have hx2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [hb, hπ, (Set.mem_Icc.mp hx).2]
    intro hz
    have h3 : (0:ℝ) < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hx1) (by linarith [hx2, hπ])
    rw [hz] at h3
    linarith
  have hpt : ∀ x ∈ Set.uIcc b (1/2:ℝ), ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
      = (Real.sin (Real.pi * ((n:ℝ) + 1) * x) / Real.sin (Real.pi * x)) ^ 2 := by
    intro x hx
    exact kernel_norm_sq_eq_sin n x (hsinpos x hx)
  have hconv : 2 * ∫ x in b..(1/2:ℝ), ‖GoldbachExplicitModeledMajor.kernel n x‖ ^ 2
      = 2 * ∫ x in b..(1/2:ℝ),
          (Real.sin (Real.pi * ((n:ℝ) + 1) * x) / Real.sin (Real.pi * x)) ^ 2 := by
    refine congrArg (fun t => (2:ℝ) * t) ?_
    exact intervalIntegral.integral_congr (by intro x hx; exact hpt x hx)
  have hform : ∀ x : ℝ, 2 * ((Real.sin (Real.pi * ((n:ℝ) + 1) * x)
        / Real.sin (Real.pi * x)) ^ 2)
      = (1 - Real.cos (ω * x)) / Real.sin (Real.pi * x) ^ 2 := by
    intro x
    have e : ω * x = 2 * (Real.pi * ((n:ℝ) + 1) * x) := by rw [hω]; ring
    have hs := Real.sin_sq (Real.pi * ((n:ℝ) + 1) * x)
    rw [div_pow, e, Real.cos_two_mul, hs]
    ring
  have hconv2 : 2 * ∫ x in b..(1/2:ℝ),
      (Real.sin (Real.pi * ((n:ℝ) + 1) * x) / Real.sin (Real.pi * x)) ^ 2
      = ∫ x in b..(1/2:ℝ), (1 - Real.cos (ω * x)) / Real.sin (Real.pi * x) ^ 2 := by
    have h1 : 2 * ∫ x in b..(1/2:ℝ),
        (Real.sin (Real.pi * ((n:ℝ) + 1) * x) / Real.sin (Real.pi * x)) ^ 2
        = ∫ x in b..(1/2:ℝ), 2 * ((Real.sin (Real.pi * ((n:ℝ) + 1) * x)
            / Real.sin (Real.pi * x)) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
    rw [h1]
    exact intervalIntegral.integral_congr (by intro x hx; exact hform x)
  have hsinpos2 : ∀ x : ℝ, 0 < x → x ≤ 1/2 → 0 < Real.sin (Real.pi * x) := by
    intro x hx1 hx2
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hx1) (by nlinarith [hπ, hx2])
  have hωpos : (0:ℝ) < ω := by rw [hω]; positivity
  have hc : ContinuousOn (fun x : ℝ => 1 / Real.sin (Real.pi * x) ^ 2)
      (Set.uIcc b (1/2:ℝ)) := by
    have h2 : ContinuousOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) (Set.uIcc b (1/2:ℝ)) := by
      fun_prop
    exact ContinuousOn.div continuousOn_const h2 (fun x hx => pow_ne_zero 2 (hsinpos x hx))
  have hint1 : IntervalIntegrable (fun x : ℝ => 1 / Real.sin (Real.pi * x) ^ 2)
      MeasureTheory.volume b (1/2) := hc.intervalIntegrable
  have hint2 : IntervalIntegrable (fun x : ℝ => Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2)
      MeasureTheory.volume b (1/2) := by
    have h1 : ContinuousOn (fun x : ℝ => Real.cos (ω * x)) (Set.uIcc b (1/2:ℝ)) := by fun_prop
    have h2 : ContinuousOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) (Set.uIcc b (1/2:ℝ)) := by
      fun_prop
    exact ContinuousOn.intervalIntegrable
      (ContinuousOn.div h1 h2 (fun x hx => pow_ne_zero 2 (hsinpos x hx)))
  -- FTC for csc²: ∫_b^{1/2} csc²(πx) dx = cos(πb)/(π·sin(πb))
  have hftc : ∫ x in b..(1/2:ℝ), 1 / Real.sin (Real.pi * x) ^ 2
      = Real.cos (Real.pi * b) / (Real.pi * Real.sin (Real.pi * b)) := by
    have hG : ∀ x ∈ Set.uIcc b (1/2:ℝ),
        HasDerivAt (fun y : ℝ => -(Real.cos (Real.pi * y)) / (Real.pi * Real.sin (Real.pi * y)))
          (1 / Real.sin (Real.pi * x) ^ 2) x := by
      intro x hx
      have hsinx : Real.sin (Real.pi * x) ≠ 0 := hsinpos x hx
      have hcp : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y))
          (-(Real.sin (Real.pi * x) * Real.pi)) x := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
      have hsp : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
          (Real.cos (Real.pi * x) * Real.pi) x := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
      have hd := hcp.div hsp hsinx
      have hval : (-(Real.sin (Real.pi * x) * Real.pi) * Real.sin (Real.pi * x)
          - Real.cos (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi))
          / Real.sin (Real.pi * x) ^ 2 = -Real.pi / Real.sin (Real.pi * x) ^ 2 := by
        field_simp [hsinx]
        linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
      have hfun : (fun y : ℝ => -(Real.cos (Real.pi * y)) / (Real.pi * Real.sin (Real.pi * y)))
          = fun y : ℝ => (-(1:ℝ)/Real.pi) * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y)) := by
        funext y; field_simp
      rw [hfun]
      have h2 := hd.const_mul (-(1:ℝ)/Real.pi)
      rw [hval] at h2
      have hpi : (-(1:ℝ)/Real.pi) * (-Real.pi / Real.sin (Real.pi * x) ^ 2)
          = 1 / Real.sin (Real.pi * x) ^ 2 := by field_simp
      rw [hpi] at h2
      exact h2
    have hGc : ContinuousOn (fun y : ℝ => -(Real.cos (Real.pi * y)) / (Real.pi * Real.sin (Real.pi * y)))
        (Set.uIcc b (1/2:ℝ)) := by
      have h1 : ContinuousOn (fun y : ℝ => Real.cos (Real.pi * y)) (Set.uIcc b (1/2:ℝ)) := by
        fun_prop
      have h2 : ContinuousOn (fun y : ℝ => Real.pi * Real.sin (Real.pi * y)) (Set.uIcc b (1/2:ℝ)) := by
        fun_prop
      have h3 : ∀ x ∈ Set.uIcc b (1/2:ℝ), Real.pi * Real.sin (Real.pi * x) ≠ 0 := by
        intro x hx
        exact mul_ne_zero (ne_of_gt hπ) (hsinpos x hx)
      have h1' : ContinuousOn (fun y : ℝ => -(Real.cos (Real.pi * y))) (Set.uIcc b (1/2:ℝ)) := by
        fun_prop
      exact ContinuousOn.div h1' h2 h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hG x hx) hint1]
    have hhalf : Real.cos (Real.pi * (1/2:ℝ)) = 0 := by
      have he : Real.pi * (1/2:ℝ) = Real.pi / 2 := by ring
      rw [he, Real.cos_pi_div_two]
    have hhalfsin : Real.sin (Real.pi * (1/2:ℝ)) = 1 := by
      have he : Real.pi * (1/2:ℝ) = Real.pi / 2 := by ring
      rw [he, Real.sin_pi_div_two]
    have hgoal : (-(Real.cos (Real.pi * (1/2:ℝ))) / (Real.pi * Real.sin (Real.pi * (1/2:ℝ))))
        - (-(Real.cos (Real.pi * b)) / (Real.pi * Real.sin (Real.pi * b)))
        = Real.cos (Real.pi * b) / (Real.pi * Real.sin (Real.pi * b)) := by
      rw [hhalf, hhalfsin]
      ring
    rw [hgoal]
  have hcscint : ∫ x in b..(1/2:ℝ), (1 - Real.cos (ω * x)) / Real.sin (Real.pi * x) ^ 2
      = Real.cos (Real.pi * b) / (Real.pi * Real.sin (Real.pi * b))
        - ∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2 := by
    have hsub := intervalIntegral.integral_sub hint1 hint2
    have heq : ∫ x in b..(1/2:ℝ), (1 - Real.cos (ω * x)) / Real.sin (Real.pi * x) ^ 2
        = (∫ x in b..(1/2:ℝ), 1 / Real.sin (Real.pi * x) ^ 2)
          - (∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2) := by
      rw [← hsub]
      exact intervalIntegral.integral_congr (by intro x hx; ring)
    rw [heq, hftc]
  rw [hsplit, hconv, hconv2, hcscint]
  -- remaining: |∫ cos(ωx)/sin²(πx)| ≤ 1/(π(n+1)·sin²(πb)), by parts with f = csc²(πx)
  have hIBP : |∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2|
      ≤ 1 / (Real.pi * ((n:ℝ) + 1) * Real.sin (Real.pi * b) ^ 2) := by
    have hωne : ω ≠ 0 := ne_of_gt hωpos
    have hfp : ∀ x : ℝ, 0 < x → x ≤ 1/2 →
        HasDerivAt (fun y : ℝ => 1 / Real.sin (Real.pi * y) ^ 2)
          (-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3) x := by
      intro x hx1 hx2
      have hsinx : Real.sin (Real.pi * x) ≠ 0 := ne_of_gt (hsinpos2 x hx1 hx2)
      have hs : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
          (Real.cos (Real.pi * x) * Real.pi) x := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
      have hsq : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y) * Real.sin (Real.pi * y))
          ((Real.cos (Real.pi * x) * Real.pi) * Real.sin (Real.pi * x)
            + Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)) x :=
        hs.mul hs
      have hdiv : HasDerivAt ((fun _ : ℝ => (1:ℝ))
            / (fun y : ℝ => Real.sin (Real.pi * y) * Real.sin (Real.pi * y)))
          (((0:ℝ) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * x))
            - 1 * ((Real.cos (Real.pi * x) * Real.pi) * Real.sin (Real.pi * x)
              + Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)))
          / (Real.sin (Real.pi * x) * Real.sin (Real.pi * x)) ^ 2) x :=
        (hasDerivAt_const x (1:ℝ)).div hsq (mul_ne_zero hsinx hsinx)
      have hfun : ((fun _ : ℝ => (1:ℝ))
            / (fun y : ℝ => Real.sin (Real.pi * y) * Real.sin (Real.pi * y)))
          = fun y : ℝ => 1 / Real.sin (Real.pi * y) ^ 2 := by
        funext y
        simp only [Pi.div_apply, pow_two]
      rw [hfun] at hdiv
      have hV : ((0:ℝ) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * x))
            - 1 * ((Real.cos (Real.pi * x) * Real.pi) * Real.sin (Real.pi * x)
              + Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)))
          / (Real.sin (Real.pi * x) * Real.sin (Real.pi * x)) ^ 2
          = -2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3 := by
        field_simp [hsinx]
        ring
      rw [hV] at hdiv
      exact hdiv
    have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := by
      intro x
      have hid : HasDerivAt (fun y : ℝ => ω * y) ω x := by
        simpa [mul_one] using (hasDerivAt_id x).const_mul ω
      have h1 : HasDerivAt (fun y : ℝ => Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
        (Real.hasDerivAt_sin _).comp x hid
      have h2 := h1.const_mul (1/ω)
      have h3 : (1/ω) * (Real.cos (ω * x) * ω) = Real.cos (ω * x) := by field_simp
      rw [h3] at h2
      have hfun : (fun y : ℝ => (1/ω) * Real.sin (ω * y)) = fun y : ℝ => Real.sin (ω * y) / ω := by
        funext y
        simp only [div_mul_eq_mul_div, one_mul]
      rw [hfun] at h2
      exact h2
    have hfint : IntervalIntegrable (fun x : ℝ => -2 * Real.pi * Real.cos (Real.pi * x)
        / Real.sin (Real.pi * x) ^ 3) MeasureTheory.volume b (1/2) := by
      have h1 : ContinuousOn (fun x : ℝ => -2 * Real.pi * Real.cos (Real.pi * x))
          (Set.uIcc b (1/2:ℝ)) := by fun_prop
      have h2 : ContinuousOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 3) (Set.uIcc b (1/2:ℝ)) := by
        fun_prop
      exact ContinuousOn.intervalIntegrable
        (ContinuousOn.div h1 h2 (fun x hx => pow_ne_zero 3 (hsinpos x hx)))
    have hvc : ContinuousOn (fun x : ℝ => Real.sin (ω * x) / ω) (Set.uIcc b (1/2:ℝ)) := by
      have h1 : ContinuousOn (fun x : ℝ => Real.sin (ω * x)) (Set.uIcc b (1/2:ℝ)) := by fun_prop
      exact ContinuousOn.div h1 continuousOn_const (fun _ _ => hωne)
    have hcosint : IntervalIntegrable (fun x : ℝ => Real.cos (ω * x))
        MeasureTheory.volume b (1/2) := by
      have h1 : ContinuousOn (fun x : ℝ => Real.cos (ω * x)) (Set.uIcc b (1/2:ℝ)) := by fun_prop
      exact h1.intervalIntegrable
    have huu' : ∀ x ∈ Set.Ioo (min b (1/2:ℝ)) (max b (1/2:ℝ)),
        HasDerivAt (fun y : ℝ => 1 / Real.sin (Real.pi * y) ^ 2)
          (-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3) x := by
      intro x hx
      rw [min_eq_left hb, max_eq_right hb] at hx
      exact hfp x (lt_trans hb0 hx.1) (le_of_lt hx.2)
    have hvv' : ∀ x ∈ Set.Ioo (min b (1/2:ℝ)) (max b (1/2:ℝ)),
        HasDerivAt (fun y : ℝ => Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := fun x _ => hv x
    have hcore := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun x : ℝ => 1 / Real.sin (Real.pi * x) ^ 2)
      (v := fun x : ℝ => Real.sin (ω * x) / ω) hc hvc huu' hvv' hfint hcosint
    -- f(1/2)·v(1/2) = 0 since sin(ω/2) = sin(π(n+1)) = 0
    have hsinhalf : Real.sin (ω * (1/2:ℝ)) = 0 := by
      have he : ω * (1/2:ℝ) = Real.pi * ((n:ℝ) + 1) := by rw [hω]; ring
      rw [he, show Real.pi * ((n:ℝ) + 1) = (((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi from by
        push_cast; ring, Real.sin_int_mul_pi]
    have hfhalf : (1:ℝ) / Real.sin (Real.pi * (1/2:ℝ)) ^ 2 = 1 := by
      have he : Real.pi * (1/2:ℝ) = Real.pi / 2 := by ring
      rw [he, Real.sin_pi_div_two]
      norm_num
    have hzero : (1 / Real.sin (Real.pi * (1/2:ℝ)) ^ 2) * (Real.sin (ω * (1/2:ℝ)) / ω) = 0 := by
      rw [hsinhalf, hfhalf]
      simp
    have hcore' : ∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2
        = -((1 / Real.sin (Real.pi * b) ^ 2) * (Real.sin (ω * b) / ω)
          + ∫ x in b..(1/2:ℝ), (-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω)) := by
      have heq : ∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2
          = ∫ x in b..(1/2:ℝ), 1 / Real.sin (Real.pi * x) ^ 2 * Real.cos (ω * x) :=
        intervalIntegral.integral_congr (by intro x hx; ring)
      rw [heq, hcore, hzero]
      ring
    have hfpneg : ∀ x : ℝ, 0 < x → x ≤ 1/2 →
        (-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3) ≤ 0 := by
      intro x hx1 hx2
      have hmem : Real.pi * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> nlinarith [hπ, hx1, hx2]
      have hcos : 0 ≤ Real.cos (Real.pi * x) := Real.cos_nonneg_of_mem_Icc hmem
      have hsin : (0:ℝ) < Real.sin (Real.pi * x) ^ 3 := pow_pos (hsinpos2 x hx1 hx2) 3
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hcos, hsin, hπ]) hsin.le
    -- |∫ fp·sin/ω| ≤ f(b)/ω  (since ∫|fp| = f(b) − f(1/2) ≤ f(b))
    have habsint : |∫ x in b..(1/2:ℝ), (-2 * Real.pi * Real.cos (Real.pi * x)
          / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω)|
        ≤ 1 / (Real.sin (Real.pi * b) ^ 2 * ω) := by
      have hAc : ContinuousOn (fun x : ℝ => -2 * Real.pi * Real.cos (Real.pi * x)
          / Real.sin (Real.pi * x) ^ 3) (Set.uIcc b (1/2:ℝ)) := by
        have h1 : ContinuousOn (fun x : ℝ => -2 * Real.pi * Real.cos (Real.pi * x))
            (Set.uIcc b (1/2:ℝ)) := by fun_prop
        have h2 : ContinuousOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 3)
            (Set.uIcc b (1/2:ℝ)) := by fun_prop
        exact ContinuousOn.div h1 h2 (fun x hx => pow_ne_zero 3 (hsinpos x hx))
      have hnorm' : |∫ x in b..(1/2:ℝ), (-2 * Real.pi * Real.cos (Real.pi * x)
          / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω)|
          ≤ ∫ x in b..(1/2:ℝ), |(-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω)| := by
        have hnorm := intervalIntegral.norm_integral_le_integral_norm hb
          (μ := MeasureTheory.volume)
          (f := fun x : ℝ => (-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω))
        rw [Real.norm_eq_abs] at hnorm
        exact hnorm
      have hsplit3 : ∫ x in b..(1/2:ℝ),
          |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
            * (Real.sin (ω * x) / ω)|
          = (1/ω) * ∫ x in b..(1/2:ℝ),
            |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
              * Real.sin (ω * x)| := by
        rw [← intervalIntegral.integral_const_mul (1/ω)]
        refine intervalIntegral.integral_congr (by
          intro x _
          show |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
              * (Real.sin (ω * x) / ω)|
              = (1:ℝ)/ω * |(-2 * Real.pi * Real.cos (Real.pi * x)
                / Real.sin (Real.pi * x) ^ 3) * Real.sin (ω * x)|
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hωpos]
          ring)
      have hAbs1 : IntervalIntegrable (fun x : ℝ =>
          |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
            * Real.sin (ω * x)|) MeasureTheory.volume b (1/2) := by
        have hmul : ContinuousOn (fun x : ℝ => (-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3) * Real.sin (ω * x)) (Set.uIcc b (1/2:ℝ)) := by
          have hs1 : ContinuousOn (fun x : ℝ => Real.sin (ω * x)) (Set.uIcc b (1/2:ℝ)) := by
            fun_prop
          exact ContinuousOn.mul hAc hs1
        exact hmul.abs.intervalIntegrable
      have hAbs2 : IntervalIntegrable (fun x : ℝ =>
          |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)|)
          MeasureTheory.volume b (1/2) := hAc.abs.intervalIntegrable
      have hmono : ∫ x in b..(1/2:ℝ),
          |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
            * Real.sin (ω * x)|
          ≤ ∫ x in b..(1/2:ℝ),
            |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)| := by
        refine intervalIntegral.integral_mono_on (by linarith) hAbs1 hAbs2 ?_
        intro x hx
        have hx1 : 0 < x := by linarith [(Set.mem_Icc.mp hx).1, hb0]
        have hx2 : x ≤ 1/2 := (Set.mem_Icc.mp hx).2
        have h1 : |Real.sin (ω * x)| ≤ 1 := Real.abs_sin_le_one (ω * x)
        have h2 : 0 ≤ |(-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3)| := abs_nonneg _
        calc |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
              * Real.sin (ω * x)|
            = |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)|
              * |Real.sin (ω * x)| := by rw [abs_mul]
          _ ≤ |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)| * 1 :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)| := by
              ring
      have hintfpabs : ∫ x in b..(1/2:ℝ),
          |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)|
          = 1 / Real.sin (Real.pi * b) ^ 2 - 1 := by
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
          have h1 : min b (1/2:ℝ) ≤ x ∧ x ≤ max b (1/2:ℝ) := Set.mem_Icc.mp hx
          rw [min_eq_left hb, max_eq_right hb] at h1
          exact hfp x (lt_of_lt_of_le hb0 h1.1) h1.2) hfint
        have habs : ∫ x in b..(1/2:ℝ),
            |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)|
            = -∫ x in b..(1/2:ℝ), (-2 * Real.pi * Real.cos (Real.pi * x)
              / Real.sin (Real.pi * x) ^ 3) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr (by
            intro x hx
            rw [Set.uIcc_of_le hb] at hx
            exact abs_eq_neg_self.mpr (hfpneg x (lt_of_lt_of_le hb0 (Set.mem_Icc.mp hx).1)
              (Set.mem_Icc.mp hx).2))
        rw [habs, hftc2, hfhalf]
        ring
      have h1 : (1:ℝ)/ω * ∫ x in b..(1/2:ℝ),
          |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
            * Real.sin (ω * x)|
          ≤ (1:ℝ)/ω * ∫ x in b..(1/2:ℝ),
            |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)| :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt (div_pos (by norm_num : (0:ℝ) < 1) hωpos))
      have h2 : (1:ℝ)/ω * (1 / Real.sin (Real.pi * b) ^ 2 - 1)
          ≤ 1 / (Real.sin (Real.pi * b) ^ 2 * ω) := by
        have hle : (1:ℝ)/ω * (1 / Real.sin (Real.pi * b) ^ 2 - 1)
            ≤ (1:ℝ)/ω * (1 / Real.sin (Real.pi * b) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (le_of_lt (div_pos (by norm_num : (0:ℝ) < 1) hωpos))
        calc (1:ℝ)/ω * (1 / Real.sin (Real.pi * b) ^ 2 - 1)
            ≤ (1:ℝ)/ω * (1 / Real.sin (Real.pi * b) ^ 2) := hle
          _ = 1 / (Real.sin (Real.pi * b) ^ 2 * ω) := by
              field_simp
      calc |∫ x in b..(1/2:ℝ), (-2 * Real.pi * Real.cos (Real.pi * x)
          / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω)|
          ≤ ∫ x in b..(1/2:ℝ), |(-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω)| := hnorm'
        _ = (1:ℝ)/ω * ∫ x in b..(1/2:ℝ),
            |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)
              * Real.sin (ω * x)| := hsplit3
        _ ≤ (1:ℝ)/ω * ∫ x in b..(1/2:ℝ),
            |(-2 * Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)| := h1
        _ = (1:ℝ)/ω * (1 / Real.sin (Real.pi * b) ^ 2 - 1) := by rw [hintfpabs]
        _ ≤ 1 / (Real.sin (Real.pi * b) ^ 2 * ω) := h2
    -- assemble: |f(b)·sin(ωb)/ω + ∫fp·sin/ω| ≤ f(b)/ω + f(b)/ω = 1/(π(n+1)sin²(πb))
    have hsinb : (0:ℝ) < Real.sin (Real.pi * b) ^ 2 := pow_pos (hsinpos2 b hb0 hb) 2
    have hstep : |(1 / Real.sin (Real.pi * b) ^ 2) * (Real.sin (ω * b) / ω)
          + (∫ x in b..(1/2:ℝ), (-2 * Real.pi * Real.cos (Real.pi * x)
            / Real.sin (Real.pi * x) ^ 3) * (Real.sin (ω * x) / ω))|
        ≤ (1 / Real.sin (Real.pi * b) ^ 2) / ω
          + 1 / (Real.sin (Real.pi * b) ^ 2 * ω) := by
      have h1 : |(1 / Real.sin (Real.pi * b) ^ 2) * (Real.sin (ω * b) / ω)|
          ≤ (1 / Real.sin (Real.pi * b) ^ 2) / ω := by
        rw [abs_mul, abs_of_pos (div_pos one_pos hsinb), abs_div, abs_of_pos hωpos]
        have h0 : 0 ≤ 1 / Real.sin (Real.pi * b) ^ 2 := div_nonneg zero_le_one hsinb.le
        have hdiv : |Real.sin (ω * b)| / ω ≤ 1 / ω :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one (ω * b)) hωpos.le
        calc (1:ℝ) / Real.sin (Real.pi * b) ^ 2 * (|Real.sin (ω * b)| / ω)
            ≤ 1 / Real.sin (Real.pi * b) ^ 2 * (1 / ω) :=
              mul_le_mul_of_nonneg_left hdiv h0
          _ = 1 / Real.sin (Real.pi * b) ^ 2 / ω := by
              rw [mul_one_div]
      exact le_trans (abs_add_le _ _) (add_le_add h1 habsint)
    have hfinal : (1 / Real.sin (Real.pi * b) ^ 2) / ω
        + 1 / (Real.sin (Real.pi * b) ^ 2 * ω)
        = 1 / (Real.pi * ((n:ℝ) + 1) * Real.sin (Real.pi * b) ^ 2) := by
      rw [hω]
      field_simp
      ring
    rw [hcore', abs_neg]
    exact le_trans hstep (le_of_eq hfinal)
  have hfin : (Real.cos (Real.pi * b) / (Real.pi * Real.sin (Real.pi * b))
      - ∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2)
      - Real.cos (Real.pi * b) / (Real.pi * Real.sin (Real.pi * b))
      = -∫ x in b..(1/2:ℝ), Real.cos (ω * x) / Real.sin (Real.pi * x) ^ 2 := by
    ring
  rw [hfin, abs_neg]
  exact hIBP

/-- Real divisor form: `Re c_q(n) = ∑_{d | (q,n)} d · μ(q/d)` as a real sum. -/
lemma csum_re_divisor_real (q n : ℕ) (hq : 0 < q) :
    (csum q n).re
      = ∑ d ∈ Nat.divisors (Nat.gcd q n),
          ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * ((d : ℕ) : ℝ) := by
  rw [csum_eq_intCast q n hq, Complex.intCast_re]
  push_cast
  rfl

/-- Divisor swap for the signed `T₁` sum: for any finite family of moduli `s`,
`∑_{q∈s} Re c_q(n)/φ(q)²` rearranges into `∑_{d∣n} d · ∑_{q∈s, d∣q} μ(q/d)/φ(q)²`.
This is the basis for uniform signed bounds: the inner Möbius sums cancel. -/
lemma t1_divisor_swap (s : Finset ℕ) (n : ℕ) (hn : 0 < n) (hs : ∀ q ∈ s, 0 < q) :
    ∑ q ∈ s, (csum q n).re / ((Nat.totient q : ℕ) : ℝ) ^ 2
      = ∑ d ∈ Nat.divisors n, ((d : ℕ) : ℝ) * ∑ q ∈ s.filter (fun q => d ∣ q),
          ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) / ((Nat.totient q : ℕ) : ℝ) ^ 2 := by
  classical
  have key : ∀ q ∈ s, (csum q n).re / ((Nat.totient q : ℕ) : ℝ) ^ 2
      = ∑ d ∈ (Nat.divisors n).filter (fun d => d ∣ q),
          ((d : ℕ) : ℝ) * (((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)
            / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
    intro q hq
    have hq0 : 0 < q := hs q hq
    have hg0 : Nat.gcd q n ≠ 0 := Nat.ne_of_gt (by
      rw [Nat.gcd_comm]; exact Nat.gcd_pos_of_pos_right n hq0)
    have hdiv : Nat.divisors (Nat.gcd q n) = (Nat.divisors n).filter (fun d => d ∣ q) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro h
        exact ⟨⟨Nat.dvd_trans h.1 (Nat.gcd_dvd_right q n), Nat.ne_of_gt hn⟩,
          Nat.dvd_trans h.1 (Nat.gcd_dvd_left q n)⟩
      · intro h
        exact ⟨Nat.dvd_gcd h.2 h.1.1, hg0⟩
    rw [csum_re_divisor_real q n hq0, hdiv, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hswap : ∑ q ∈ s, ∑ d ∈ (Nat.divisors n).filter (fun d => d ∣ q),
      ((d : ℕ) : ℝ) * (((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)
        / ((Nat.totient q : ℕ) : ℝ) ^ 2)
    = ∑ d ∈ Nat.divisors n, ∑ q ∈ s.filter (fun q => d ∣ q),
        ((d : ℕ) : ℝ) * (((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)
          / ((Nat.totient q : ℕ) : ℝ) ^ 2) := by
    refine Finset.sum_comm' fun q d => ?_
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
    · intro h
      exact ⟨h.1.1, ⟨h.2, h.1.2⟩⟩
  rw [Finset.sum_congr rfl (fun q hq => key q hq), hswap]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]

/-- `16^{ω(k)} ≤ 2^24 · k` for `k > 0`: only six primes lie below 16, and each prime
`p ≥ 16` contributes `16 ≤ p`. -/
lemma sixteen_pow_primeFactors_card_le (k : ℕ) (hk : 0 < k) :
    (16 : ℝ) ^ k.primeFactors.card ≤ 2 ^ 24 * (k : ℝ) := by
  have h6 : (Finset.range 16).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
  have hcard : ((k.primeFactors).filter (fun p => p < 16)).card ≤ 6 := by
    have hsub : ((k.primeFactors).filter (fun p => p < 16))
        ⊆ (Finset.range 16).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.2, hp.1.1⟩
    calc ((k.primeFactors).filter (fun p => p < 16)).card
        ≤ ((Finset.range 16).filter Nat.Prime).card := Finset.card_le_card hsub
      _ = 6 := by rw [h6]; decide
  have hsplit := Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => p < 16)
    (fun _ => (16 : ℝ))
  have hsmall : (∏ p ∈ (k.primeFactors).filter (fun p => p < 16), (16 : ℝ)) ≤ 2 ^ 24 := by
    rw [Finset.prod_const]
    calc (16 : ℝ) ^ ((k.primeFactors).filter (fun p => p < 16)).card
        ≤ (16 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ (2 : ℝ) ^ 24 := by norm_num
  have hlarge : (∏ p ∈ (k.primeFactors).filter (fun p => ¬(p < 16)), (16 : ℝ)) ≤ (k : ℝ) := by
    have h1 : ((k.primeFactors).filter (fun p => ¬(p < 16))).prod (fun _ => 16)
        ≤ ((k.primeFactors).filter (fun p => ¬(p < 16))).prod (fun p => p) :=
      Finset.prod_le_prod (fun p hp => by
        rw [Finset.mem_filter] at hp
        exact Nat.not_lt.mp hp.2)
    have h2 : ((k.primeFactors).filter (fun p => ¬(p < 16))).prod (fun p => p)
        ≤ k.primeFactors.prod (fun p => p) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        (fun p hp _ => Nat.succ_le_of_lt (Nat.pos_of_mem_primeFactors hp))
    have h3 : k.primeFactors.prod (fun p => p) ≤ k :=
      Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
    exact_mod_cast h1.trans (h2.trans h3)
  have hprod : ∏ p ∈ k.primeFactors, (16 : ℝ) = (16 : ℝ) ^ k.primeFactors.card :=
    Finset.prod_const 16
  calc (16 : ℝ) ^ k.primeFactors.card = ∏ p ∈ k.primeFactors, (16 : ℝ) := hprod.symm
    _ = (∏ p ∈ (k.primeFactors).filter (fun p => p < 16), (16 : ℝ))
        * ∏ p ∈ (k.primeFactors).filter (fun p => ¬(p < 16)), (16 : ℝ) := hsplit.symm
    _ ≤ 2 ^ 24 * (k : ℝ) := mul_le_mul hsmall hlarge (by positivity) (by positivity)

/-- `1/φ(k)² ≤ 4096/(√k·k)` for `k > 0`: elementary polynomial tail bound. -/
lemma inv_totient_sq_le (k : ℕ) (hk : 0 < k) :
    1 / ((Nat.totient k : ℕ) : ℝ) ^ 2 ≤ 4096 / (Real.sqrt k * (k : ℝ)) := by
  have hphi : (k : ℝ) / 2 ^ k.primeFactors.card ≤ (Nat.totient k : ℝ) := by
    have hq := Nat.totient_eq_mul_prod_factors k
    simp only [inv_eq_one_div] at hq
    have hfac : ∀ p ∈ k.primeFactors, (1:ℚ)/2 ≤ 1 - 1/(p:ℚ) := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hp2 : (2:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp.1.two_le
      have hinv : 1/(p:ℚ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod : (1:ℚ)/2^k.primeFactors.card ≤ ∏ p ∈ k.primeFactors, (1 - 1/(p:ℚ)) := by
      have heq : ((1:ℚ)/2)^k.primeFactors.card = (1:ℚ)/2^k.primeFactors.card := by
        rw [div_pow, one_pow]
      rw [← heq, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun p _ => by norm_num) fun p hp => hfac p hp
    have hstep : (k:ℚ) * ((1:ℚ)/2^k.primeFactors.card) ≤ (Nat.totient k : ℚ) := by
      calc (k:ℚ) * ((1:ℚ)/2^k.primeFactors.card)
          ≤ (k:ℚ) * ∏ p ∈ k.primeFactors, (1 - 1/(p:ℚ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((Nat.totient k : ℕ) : ℚ) := hq.symm
    have h2 := mul_le_mul_of_nonneg_right hstep
      (by positivity : 0 ≤ (2:ℚ) ^ k.primeFactors.card)
    have h3 : (k:ℚ) * ((1:ℚ)/((2:ℚ)^k.primeFactors.card) * ((2:ℚ)^k.primeFactors.card)) = k := by
      field_simp
    have hcast : (k:ℚ) ≤ ((Nat.totient k : ℕ) : ℚ) * ((2:ℚ)^k.primeFactors.card) := by
      rwa [mul_assoc, h3] at h2
    have hRat : ((k:ℚ) : ℝ)
        ≤ ((Nat.totient k : ℕ) : ℚ) * (((2:ℚ)^k.primeFactors.card) : ℝ) := by
      have h0 : (((Nat.totient k : ℕ) : ℚ) * ((2:ℚ)^k.primeFactors.card) : ℝ)
          = ((Nat.totient k : ℕ) : ℝ) * ((2:ℝ)^k.primeFactors.card) := by
        push_cast; ring
      rw [h0]
      exact_mod_cast hcast
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ) ^ k.primeFactors.card)]
    exact hRat
  have hpow : (4 : ℝ) ^ k.primeFactors.card ≤ 4096 * Real.sqrt k := by
    have hsq : ((4 : ℝ) ^ k.primeFactors.card) ^ 2 ≤ (4096 * Real.sqrt k) ^ 2 := by
      have h1 : ((4 : ℝ) ^ k.primeFactors.card) ^ 2 = (16 : ℝ) ^ k.primeFactors.card := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h2 : (4096 * Real.sqrt k) ^ 2 = 2 ^ 24 * (k : ℝ) := by
        have h4096 : (4096 : ℝ) ^ 2 = 2 ^ 24 := by norm_num
        rw [mul_pow, h4096, Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ))]
      rw [h1, h2]
      exact sixteen_pow_primeFactors_card_le k hk
    exact (sq_le_sq₀ (pow_nonneg (by norm_num) _) (by positivity)).mp hsq
  have hpos : 0 < (Nat.totient k : ℕ) := Nat.totient_pos.mpr hk
  have hφpos : 0 < (Nat.totient k : ℝ) := by exact_mod_cast hpos
  have hstep : 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2
      ≤ ((4 : ℝ) ^ k.primeFactors.card) / ((k : ℝ) ^ 2) := by
    have h2 : 1 / (Nat.totient k : ℝ) ≤ (2:ℝ)^k.primeFactors.card / (k:ℝ) := by
      have hkle : (k:ℝ) ≤ 2 ^ k.primeFactors.card * (Nat.totient k : ℝ) := by
        have h := hphi
        rwa [div_le_iff₀ (by positivity : 0 < (2:ℝ) ^ k.primeFactors.card), mul_comm] at h
      rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)), mul_comm, mul_one_div, div_le_iff₀ hφpos]
      exact hkle
    have h3 : (1 / (Nat.totient k : ℝ)) ^ 2
        ≤ ((2:ℝ)^k.primeFactors.card / (k:ℝ)) ^ 2 :=
      (sq_le_sq₀ (by positivity : 0 ≤ 1 / (Nat.totient k : ℝ))
        (by positivity : 0 ≤ (2:ℝ)^k.primeFactors.card / (k:ℝ))).mpr h2
    have h4 : ((2:ℝ)^k.primeFactors.card / (k:ℝ)) ^ 2
        = ((4 : ℝ) ^ k.primeFactors.card) / ((k : ℝ) ^ 2) := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul]
      norm_num
    calc 1 / (Nat.totient k : ℝ) ^ 2 = (1 / (Nat.totient k : ℝ)) ^ 2 := by
          rw [div_pow, one_pow]
      _ ≤ ((2:ℝ)^k.primeFactors.card / (k:ℝ)) ^ 2 := h3
      _ = ((4 : ℝ) ^ k.primeFactors.card) / ((k : ℝ) ^ 2) := h4
  have hfinal : ((4 : ℝ) ^ k.primeFactors.card) / ((k : ℝ) ^ 2)
      ≤ 4096 / (Real.sqrt k * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsqrt : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt (by positivity : 0 ≤ (k:ℝ))
    calc (4 : ℝ) ^ k.primeFactors.card * (Real.sqrt k * (k:ℝ))
        ≤ 4096 * Real.sqrt k * (Real.sqrt k * (k:ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.sqrt_nonneg k) (by positivity : 0 ≤ (k:ℝ)))
      _ = 4096 * ((Real.sqrt k * Real.sqrt k) * (k:ℝ)) := by ring
      _ = 4096 * ((k : ℝ) * (k : ℝ)) := by rw [hsqrt]
      _ = 4096 * (k : ℝ) ^ 2 := by ring
  exact hstep.trans hfinal

/-- Uniform tail: `∑_{M < k ≤ N} 1/φ(k)² ≤ 24576/√M` for `M > 0`.  Elementary
(polynomial decay), no PNT needed. -/
lemma sum_inv_totient_sq_tail (M N : ℕ) (hM : 0 < M) :
    (∑ k ∈ Finset.Ioc M N, 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2) ≤ 24576 / Real.sqrt M := by
  have hterm : ∀ k : ℕ, 0 < k → 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2
      ≤ 16384 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
    intro k hk
    have hkpos : 0 < (k:ℝ) := by positivity
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
    have hsk1 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr (by positivity : 0 < (k:ℝ) + 1)
    have hk1 : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hk)
    have hk2 : (k:ℝ) ≤ (k:ℝ) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ (k:ℝ))
    have hdiff : (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt (k + 1) + Real.sqrt k) = 1 := by
      rw [sub_mul, mul_add, mul_add,
        Real.mul_self_sqrt (by positivity : 0 ≤ (k:ℝ) + 1),
        Real.mul_self_sqrt (by positivity : 0 ≤ (k:ℝ))]
      ring
    have hsplit : Real.sqrt ((k:ℝ) * ((k:ℝ) + 1)) = Real.sqrt k * Real.sqrt (k + 1) :=
      Real.sqrt_mul (by positivity : 0 ≤ (k:ℝ)) ((k:ℝ) + 1)
    have hkey : Real.sqrt ((k:ℝ) * ((k:ℝ) + 1)) ≤ 3 * (k:ℝ) - 1 := by
      have hb : 0 ≤ 3 * (k:ℝ) - 1 := by linarith
      have hsq : (Real.sqrt ((k:ℝ) * ((k:ℝ) + 1))) ^ 2 ≤ (3 * (k:ℝ) - 1) ^ 2 := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ) * ((k:ℝ) + 1))]
        nlinarith
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hb).mp hsq
    have hA : Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k) ≤ 4 * (k:ℝ) := by
      have ht2 : Real.sqrt (k + 1) * Real.sqrt (k + 1) = (k:ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity : 0 ≤ (k:ℝ) + 1)
      have h2 := hkey
      rw [hsplit] at h2
      linarith
    have hts : Real.sqrt (k + 1) - Real.sqrt k = 1 / (Real.sqrt (k + 1) + Real.sqrt k) := by
      rw [eq_div_iff_mul_eq (ne_of_gt (add_pos hsk1 hsk))]
      exact hdiff
    have hB : Real.sqrt (k + 1) ≤ 4 * (k:ℝ) * (Real.sqrt (k + 1) - Real.sqrt k) := by
      have h2 : Real.sqrt (k + 1) ≤ 4 * (k:ℝ) / (Real.sqrt (k + 1) + Real.sqrt k) := by
        rw [le_div_iff₀ (add_pos hsk1 hsk)]
        exact hA
      have h3 : 4 * (k:ℝ) * (Real.sqrt (k + 1) - Real.sqrt k)
          = 4 * (k:ℝ) / (Real.sqrt (k + 1) + Real.sqrt k) := by
        rw [hts, mul_one_div]
      rw [h3]
      exact h2
    have hfrac : 1 / Real.sqrt k - 1 / Real.sqrt (k + 1)
        = (Real.sqrt (k + 1) - Real.sqrt k) / (Real.sqrt k * Real.sqrt (k + 1)) := by
      rw [div_sub_div (1:ℝ) (1:ℝ) (ne_of_gt hsk) (ne_of_gt hsk1)]
      simp only [one_mul, mul_one]
    have hsecond : 1 / (Real.sqrt k * (k:ℝ))
        ≤ 4 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
      rw [hfrac, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hsk hkpos) (mul_pos hsk hsk1)]
      have hmul : Real.sqrt k * Real.sqrt (k + 1)
          ≤ 4 * (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt k * (k:ℝ)) := by
        have h := hB
        nlinarith [hsk]
      simpa using hmul
    calc 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2
        ≤ 4096 / (Real.sqrt k * (k:ℝ)) := inv_totient_sq_le k hk
      _ ≤ 16384 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
          have h5 : 4096 / (Real.sqrt k * (k:ℝ))
              = 4096 * (1 / (Real.sqrt k * (k:ℝ))) := (mul_one_div _ _).symm
          rw [h5]
          calc 4096 * (1 / (Real.sqrt k * (k:ℝ)))
              ≤ 4096 * (4 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1))) :=
                mul_le_mul_of_nonneg_left hsecond (by norm_num)
            _ = 16384 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
                rw [← mul_assoc]
                norm_num
  have hsum : (∑ k ∈ Finset.Ioc M N, 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ioc M N, (16384 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1))) :=
    Finset.sum_le_sum fun k hk => hterm k (lt_trans hM (Finset.mem_Ioc.mp hk).1)
  have htele : ∀ j : ℕ, (∑ k ∈ Finset.Ioc M (M + j),
        (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)))
      = 1 / Real.sqrt (M + 1) - 1 / Real.sqrt (M + j + 1) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, Finset.Ioc_eq_empty_of_le (Nat.le_refl M), Finset.sum_empty,
        Nat.cast_zero, add_zero]
      linarith
    | succ j ih =>
      have hMN : M ≤ M + j := Nat.le_add_right M j
      have hC : Real.sqrt ((Nat.cast M + Nat.cast (j + 1)) + 1)
          = Real.sqrt (Nat.cast (M + j + 1) + 1) :=
        congrArg Real.sqrt (by push_cast; ring)
      have hMj : (Nat.cast (M + j + 1) : ℝ) = Nat.cast M + Nat.cast j + 1 := by
        push_cast; ring
      rw [show M + (j + 1) = M + j + 1 from by ring, Finset.sum_Ioc_succ_top hMN, ih, hC, hMj]
      linarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by positivity : 0 < (M:ℝ))
  rcases Nat.lt_or_ge N (M + 1) with hN | hN
  · have hempty : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty_of_le (Nat.lt_succ_iff.mp hN)
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (by norm_num) hsM.le
  · have hleM : M ≤ N := Nat.le_trans (Nat.le_succ M) hN
    have htel := htele (N - M)
    rw [Nat.add_sub_cancel' hleM] at htel
    have hNcast : (Nat.cast M + Nat.cast (N - M) : ℝ) = Nat.cast N := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hleM]
    have hstep1 : (∑ k ∈ Finset.Ioc M N, 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2)
        ≤ 16384 * (1 / Real.sqrt (M + 1) - 1 / Real.sqrt (N + 1)) := by
      calc (∑ k ∈ Finset.Ioc M N, 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Ioc M N, (16384 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1))) := hsum
        _ = 16384 * ∑ k ∈ Finset.Ioc M N, (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) :=
            (Finset.mul_sum _ _ _).symm
        _ = 16384 * (1 / Real.sqrt (M + 1) - 1 / Real.sqrt (N + 1)) := by rw [htel, hNcast]
    have hbound : 1 / Real.sqrt (M + 1) - 1 / Real.sqrt (N + 1) ≤ 1 / Real.sqrt (M + 1) := by
      have hposN : 0 ≤ 1 / Real.sqrt (N + 1) :=
        div_nonneg zero_le_one (Real.sqrt_nonneg (N + 1))
      linarith
    have hstep2 : 16384 * (1 / Real.sqrt (M + 1) - 1 / Real.sqrt (N + 1))
        ≤ 16384 / Real.sqrt M := by
      have h1 : 16384 * (1 / Real.sqrt (M + 1) - 1 / Real.sqrt (N + 1))
          ≤ 16384 * (1 / Real.sqrt (M + 1)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      have h2 : 16384 * (1 / Real.sqrt (M + 1)) = 16384 / Real.sqrt (M + 1) :=
        mul_one_div _ _
      have h3 : 16384 / Real.sqrt (M + 1) ≤ 16384 / Real.sqrt M := by
        have hsM1 : 0 < Real.sqrt (M + 1) :=
          Real.sqrt_pos.mpr (by positivity : 0 < (M:ℝ) + 1)
        rw [div_le_div_iff₀ hsM1 hsM]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)) (by norm_num)
      exact (h1.trans h2.le).trans h3
    calc (∑ k ∈ Finset.Ioc M N, 1 / ((Nat.totient k : ℕ) : ℝ) ^ 2)
        ≤ 16384 * (1 / Real.sqrt (M + 1) - 1 / Real.sqrt (N + 1)) := hstep1
      _ ≤ 16384 / Real.sqrt M := hstep2
      _ ≤ 24576 / Real.sqrt M := by
          rw [div_le_div_iff₀ hsM hsM]
          exact mul_le_mul_of_nonneg_right (by norm_num : (16384:ℝ) ≤ 24576)
            (Real.sqrt_nonneg M)




/-! ### Outer-specific structure: set algebra, vacuity threshold, target measurability -/

section OuterCore

/-- Set algebra: the remainder is `wideArcs ∖ (arcs ∪ lowWideArcs)` — the wide arcs
that are neither original major arcs nor low-modulus wide arcs. -/
lemma remainder_eq (n : ℕ) :
    remainderRegion n = wideArcsRegion n \ (arcsRegion n ∪ lowWideArcsRegion n) := by
  unfold remainderRegion lowPartRegion
  ext t
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

/-- **Vacuity threshold.** If `Q₁(n) ≤ Q(n)` then `wideArcs ⊆ lowWideArcs` (same radius
`H/(qn)`, fewer moduli), so the remainder — and hence also `remainder ∖ inner` — is
empty. This holds for every `n ≲ 6.2·10⁸`, where the medium-modulus regime has not
started; the floor is trivial there. -/
lemma remainder_eq_empty (n : ℕ) (h : Q1f n ≤ Qf n) : remainderRegion n = ∅ := by
  have hw : wideArcsRegion n ⊆ lowWideArcsRegion n := by
    intro t ht
    unfold wideArcsRegion at ht
    obtain ⟨q, a, hq1, hq2, ha, hcop, hrad⟩ := ht
    unfold lowWideArcsRegion
    exact ⟨q, a, hq1, le_trans hq2 h, ha, hcop, hrad⟩
  have hsub : wideArcsRegion n \ (arcsRegion n ∪ lowWideArcsRegion n) ⊆ ∅ := by
    intro t ht
    have h2 : t ∉ lowWideArcsRegion n := fun hmem => ht.2 (Or.inr hmem)
    exact h2 (hw ht.1)
  rw [remainder_eq]
  exact Set.subset_empty_iff.mp hsub

lemma JG_empty (n : ℕ) : JG n ∅ = 0 := by
  unfold JG
  have h0 : (fun t => (∅ : Set ℝ).indicator (fG n) t) = fun _ => (0 : ℂ) := by
    funext t
    simp
  rw [h0, intervalIntegral.integral_zero, Complex.zero_re]

/-- The frozen floor holds trivially whenever the remainder is empty. -/
lemma floor_trivial_of_Q1_le_Q (n : ℕ) (h : Q1f n ≤ Qf n) {ε : ℝ} (hε : 0 < ε) :
    -(ε * n) ≤ JG n (remainderRegion n \ innerRegion n) := by
  have hE : remainderRegion n \ innerRegion n = ∅ := by
    rw [remainder_eq_empty n h, Set.empty_sdiff]
  rw [hE, JG_empty]
  have hn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  linarith

lemma measurableSet_outerTarget (n : ℕ) :
    MeasurableSet (remainderRegion n \ innerRegion n) :=
  (measurableSet_remainderRegion n).diff (measurableSet_innerRegion n)

/-- `JG` is finitely additive over a finite pairwise-disjoint measurable family. -/
lemma JG_biUnion_disjoint (n : ℕ) {ι : Type*} [DecidableEq ι] (S : ι → Set ℝ)
    (s : Finset ι) (hS : ∀ i ∈ s, MeasurableSet (S i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    JG n (⋃ i ∈ s, S i) = ∑ i ∈ s, JG n (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (⋃ i ∈ (∅ : Finset ι), S i) = ∅ := by simp
    rw [this, JG_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    have hiS : MeasurableSet (S i) := hS i (Finset.mem_insert_self i s)
    have hmem : ∀ j ∈ s, j ≠ i := fun j hj hji => hi (hji ▸ hj)
    have hsU : MeasurableSet (⋃ j ∈ s, S j) := by
      refine Finset.measurableSet_biUnion s (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    have hdisj : Disjoint (S i) (⋃ j ∈ s, S j) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_iUnion] at ht2
      obtain ⟨j, hj, htj⟩ := ht2
      exact absurd htj (Set.disjoint_left.mp
        (hd i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
          (Ne.symm (hmem j hj))) ht1)
    have hrest : ∀ j ∈ s, MeasurableSet (S j) := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hhd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (S j) (S k) := fun j hj k hk hjk =>
      hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    rw [Finset.set_biUnion_insert, JG_add n hiS hsU hdisj, ih hrest hhd, Finset.sum_insert hi]

end OuterCore

/-! ### Annulus bridge: the paired-annulus-kernel identity in task variables

The whitelist import states its identity in `u`-space (`T a r = ∫_{-r}^{r}
E(j·(a/q+u)) du`).  The two arms below translate the `t`-space annulus integrals
`∫_{a/q−H}^{a/q−h}` and `∫_{a/q+h}^{a/q+H}` into that `u`-space form (`t = a/q + u`),
so the kernel identity applies verbatim to the task's arcs. -/

section AnnulusBridge

/-- Left arm: `[a/q − H, a/q − h]` in `t`-space is `[−H, −h]` in `u`-space. -/
lemma arm_left_integral (j : ℤ) (a q : ℕ) (H h : ℝ) :
    (∫ t in ((a:ℝ)/q - H)..((a:ℝ)/q - h), GE ((j:ℝ)*t))
      = ∫ u in (-H)..(-h), GE ((j:ℝ)*((a:ℝ)/q + u)) := by
  rw [show ((a:ℝ)/q - H : ℝ) = -H + (a:ℝ)/q from by ring,
      show ((a:ℝ)/q - h : ℝ) = -h + (a:ℝ)/q from by ring,
      ← integral_comp_add_right (f := fun t => GE ((j:ℝ)*t)) (a := -H) (b := -h) (d := (a:ℝ)/q)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 1
  ring

/-- Right arm: `[a/q + h, a/q + H]` in `t`-space is `[h, H]` in `u`-space. -/
lemma arm_right_integral (j : ℤ) (a q : ℕ) (H h : ℝ) :
    (∫ t in ((a:ℝ)/q + h)..((a:ℝ)/q + H), GE ((j:ℝ)*t))
      = ∫ u in h..H, GE ((j:ℝ)*((a:ℝ)/q + u)) := by
  rw [show ((a:ℝ)/q + h : ℝ) = h + (a:ℝ)/q from by ring,
      show ((a:ℝ)/q + H : ℝ) = H + (a:ℝ)/q from by ring,
      ← integral_comp_add_right (f := fun t => GE ((j:ℝ)*t)) (a := h) (b := H) (d := (a:ℝ)/q)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 1
  ring

/-- **Annulus bridge.**  The sum over reduced residues of the two `t`-space annulus
arm integrals equals the paired-annulus-kernel right-hand side: the Ramanujan-weighted
sinc difference `(Σ_a E(j·a/q)) · [sin(2πjH) − sin(2πjh)]/(πj)` (and `2(H−h)` at `j=0`). -/
lemma annulus_sum_bridge (q : ℕ) (j : ℤ) (h H : ℝ) (hq : 0 < q) (hh : 0 ≤ h) (hhH : h ≤ H) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ((∫ t in ((a:ℝ)/q - H)..((a:ℝ)/q - h), GE ((j:ℝ)*t))
          + ∫ t in ((a:ℝ)/q + h)..((a:ℝ)/q + H), GE ((j:ℝ)*t)))
      = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), GE ((j:ℝ)*a/q))
        * ((if j = 0 then 2 * (H - h)
            else (Real.sin (2 * Real.pi * j * H) - Real.sin (2 * Real.pi * j * h)) / (Real.pi * j) : ℝ) : ℂ) := by
  have hmod := PEqualNP.Outside.L_goldbach_skirt_paired_annulus_kernel q j h H hq hh hhH
  have hstep : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ t in ((a:ℝ)/q - H)..((a:ℝ)/q - h), GE ((j:ℝ)*t))
        + ∫ t in ((a:ℝ)/q + h)..((a:ℝ)/q + H), GE ((j:ℝ)*t))
      = (intervalIntegral (fun u => GE ((j:ℝ)*((a:ℝ)/q + u))) (-H) H MeasureTheory.volume
          - intervalIntegral (fun u => GE ((j:ℝ)*((a:ℝ)/q + u))) (-h) h MeasureTheory.volume) := by
    intro a _
    have hf : Continuous (fun u => GE ((j:ℝ)*((a:ℝ)/q + u))) := by
      have hGE : Continuous GE := continuous_GE
      have h1 : Continuous (fun u => (j:ℝ)*((a:ℝ)/q + u)) := by fun_prop
      exact hGE.comp h1
    have hAA : (∫ u in (-H)..(-h), GE ((j:ℝ)*((a:ℝ)/q + u)))
        + ∫ u in (-h)..h, GE ((j:ℝ)*((a:ℝ)/q + u))
        = ∫ u in (-H)..h, GE ((j:ℝ)*((a:ℝ)/q + u)) :=
      integral_add_adjacent_intervals (hf.intervalIntegrable (-H) (-h)) (hf.intervalIntegrable (-h) h)
    have hCC : (∫ u in (-H)..h, GE ((j:ℝ)*((a:ℝ)/q + u)))
        + ∫ u in h..H, GE ((j:ℝ)*((a:ℝ)/q + u))
        = ∫ u in (-H)..H, GE ((j:ℝ)*((a:ℝ)/q + u)) :=
      integral_add_adjacent_intervals (hf.intervalIntegrable (-H) h) (hf.intervalIntegrable h H)
    rw [arm_left_integral j a q H h, arm_right_integral j a q H h]
    linear_combination (hAA + hCC)
  rw [Finset.sum_congr rfl hstep]
  exact hmod

end AnnulusBridge

/-! ### Outer geometry: annulus radii and unit-interval containment -/

section OuterGeometry

/-- The target annulus for modulus `q` and residue `a`: inner radius `Q·n^{1/6}/(qn)`,
outer radius `H/(qn)`.  These are exactly the pieces of `remainder ∖ inner` at large `n`. -/
noncomputable def outerAnnulus (n q a : ℕ) : Set ℝ :=
  {t : ℝ | (Qf n : ℝ) * (n:ℝ)^(1/6:ℝ) / ((q:ℝ) * (n:ℝ)) < |t - (a:ℝ)/(q:ℝ)|
    ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Hf n : ℝ) / ((q:ℝ) * (n:ℝ))}

/-- The gap `x^{1/6}/4 − log₂ x`, positive on `[2^63, ∞)`. -/
private noncomputable def logSixthGap (x : ℝ) : ℝ := x^(1/6:ℝ)/4 - Real.log x / Real.log 2

/-- Logarithm grows slower than the sixth root on the far tail: `log₂ x ≤ x^{1/6}/4`
for `x ≥ 2^63` (the true ratio at `2^63` is about `23`, so the slack is comfortable). -/
lemma log2_le_quarter_sixth_root (x : ℝ) (hx : (2:ℝ)^(63:ℝ) ≤ x) :
    Real.log x / Real.log 2 ≤ x^(1/6:ℝ)/4 := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog2half : 1/2 ≤ Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≠ 1)
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ from by norm_num, Real.log_inv] at h
    linarith
  have hpow2 : ((2:ℝ)^(63:ℝ))^(1/6:ℝ) = (2:ℝ)^((21:ℝ)/2) := by
    have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) 63 (1/6:ℝ)
    rw [show (63:ℝ)*(1/6:ℝ) = (21:ℝ)/2 from by norm_num] at h
    exact h.symm
  have h10 : (2:ℝ)^(10:ℝ) = 1024 := by norm_num
  have hgt1024 : (1024:ℝ) < ((2:ℝ)^(63:ℝ))^(1/6:ℝ) := by
    rw [hpow2, ← h10, Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)]
    norm_num
  have hg' : ∀ y : ℝ, 0 < y → HasDerivAt logSixthGap
      ((1:ℝ)/24 * y^((1/6:ℝ) - 1) - 1/(y * Real.log 2)) y := by
    intro y hy0
    have hp1 : HasDerivAt (fun z : ℝ => z^(1/6:ℝ)) ((1/6:ℝ) * y^((1/6:ℝ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
    have hp2 := hp1.div_const 4
    have hl : HasDerivAt Real.log (1/y) y := by
      simpa using Real.hasDerivAt_log hy0.ne'
    have hp3 : HasDerivAt (fun z : ℝ => Real.log z / Real.log 2) ((1/y) / Real.log 2) y :=
      hl.div_const (Real.log 2)
    have hslope : (1:ℝ)/24 * y^((1/6:ℝ) - 1) - 1/(y * Real.log 2)
        = (1/6:ℝ) * y^((1/6:ℝ) - 1) / 4 - (1/y) / Real.log 2 := by
      field_simp
      ring
    rw [hslope]
    exact hp2.sub hp3
  have hg'pos : ∀ y : ℝ, (2:ℝ)^(63:ℝ) < y → 0 < deriv logSixthGap y := by
    intro y hy
    have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) 63) hy
    have hrw : (1:ℝ)/24 * (y^(1/6:ℝ)/y) = y^(1/6:ℝ)/((24:ℝ)*y) := by
      field_simp
    have hmain : (24:ℝ) < y^(1/6:ℝ) * Real.log 2 := by
      have hL : (1024:ℝ) < y^(1/6:ℝ) := by
        have h1 : ((2:ℝ)^(63:ℝ))^(1/6:ℝ) ≤ y^(1/6:ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) 63) (le_of_lt hy)
            (by norm_num)
        linarith [hgt1024, h1]
      have h2 : (24:ℝ) ≤ (1024:ℝ) * (1/2:ℝ) := by norm_num
      have h3 : (1024:ℝ) * (1/2:ℝ) ≤ (1024:ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2half (by norm_num)
      have h4 := mul_lt_mul_of_pos_right hL hlog2pos
      linarith
    rw [(hg' y hy0).deriv, Real.rpow_sub hy0 (1/6:ℝ) (1:ℝ), Real.rpow_one, sub_pos, hrw]
    have hd1 : 0 < y * Real.log 2 := mul_pos hy0 hlog2pos
    have hd2 : 0 < (24:ℝ) * y := mul_pos (by norm_num : 0 < (24:ℝ)) hy0
    rw [div_lt_div_iff₀ hd1 hd2]
    have h5 := mul_lt_mul_of_pos_right hmain hy0
    ring_nf at h5 ⊢
    exact h5
  have hmono : StrictMonoOn logSixthGap (Set.Ici ((2:ℝ)^(63:ℝ))) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · intro x hx
      have hx0 : 0 < x := by
        have h1 : (0:ℝ) < (2:ℝ)^(63:ℝ) := Real.rpow_pos_of_pos (by norm_num) 63
        have h2 : (2:ℝ)^(63:ℝ) ≤ x := Set.mem_Ici.mp hx
        linarith
      exact ((hg' x hx0).differentiableAt).differentiableWithinAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hg'pos x hx
  have hg0 : 0 < logSixthGap ((2:ℝ)^(63:ℝ)) := by
    have h3 : Real.log ((2:ℝ)^(63:ℝ)) = 63 * Real.log 2 :=
      Real.log_rpow (by norm_num : 0 < (2:ℝ)) 63
    have h7 : (63 * Real.log 2) / Real.log 2 = 63 := by field_simp
    rw [logSixthGap, hpow2, h3, h7, sub_pos, lt_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    have hbig : (252:ℝ) < (2:ℝ)^((21:ℝ)/2) := by
      have h8 := lt_of_lt_of_le hgt1024 (le_of_eq hpow2)
      linarith
    linarith
  have hgx : 0 < logSixthGap x := by
    by_cases heq : x = (2:ℝ)^(63:ℝ)
    · rw [heq]; exact hg0
    · have hlt : (2:ℝ)^(63:ℝ) < x := lt_of_le_of_ne hx (Ne.symm heq)
      exact lt_trans hg0 (hmono (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr hx) hlt)
  rw [logSixthGap] at hgx
  linarith

/-- The outer half-width is tiny: `H(n) < n/2` for `n ≥ 2^63`.  This makes every outer
annulus radius `H/(qn) < 1/q`, which is what pins the annuli inside `[0,1]`. -/
lemma Hf_lt_half (n : ℕ) (hn : 2^63 ≤ n) : (Hf n : ℝ) < (n:ℝ)/2 := by
  have hn2 : 2 ≤ n := le_trans (by norm_num : (2:ℕ) ≤ 2^63) hn
  have hn0 : 0 < (n:ℝ) := by
    have h : (0:ℕ) < n := lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hn2
    exact_mod_cast h
  have hn3 : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hn0 _
  have hQ1 : (Q1f n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ))
  have hlog : (Qf n : ℝ) ≤ ((n:ℝ)+2)^(1/3:ℝ)/16 := by
    have h1 : (Qf n : ℝ) = ((Nat.log 2 (n+2) : ℕ) : ℝ)^2 := by rw [Qf]; push_cast; ring
    have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have h2 : ((Nat.log 2 (n+2) : ℕ) : ℝ) ≤ Real.log ((n:ℝ)+2) / Real.log 2 := by
      have h3 := Real.natLog_le_logb (n+2) 2
      rw [← Real.log_div_log] at h3
      push_cast at h3
      exact h3
    have h4 : Real.log ((n:ℝ)+2) / Real.log 2 ≤ ((n:ℝ)+2)^(1/6:ℝ)/4 := by
      refine log2_le_quarter_sixth_root _ ?_
      have hnat : (2:ℝ)^(63:ℝ) ≤ (n:ℝ) + 2 := by
        have h1' : ((2^63 : ℕ) : ℝ) ≤ (n:ℝ) + 2 := by
          exact_mod_cast (le_trans hn (Nat.le_add_right n 2))
        have h2' : ((2^63 : ℕ) : ℝ) = (2:ℝ)^(63:ℝ) := by norm_num
        rw [h2'] at h1'
        exact h1'
      exact hnat
    have hL0 : 0 ≤ ((Nat.log 2 (n+2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hb0 : 0 ≤ Real.log ((n:ℝ)+2) / Real.log 2 :=
      div_nonneg (le_of_lt (Real.log_pos (by
        have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
        linarith))) hlog2p.le
    have hb1 : 0 ≤ ((n:ℝ)+2)^(1/6:ℝ)/4 :=
      div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ ((n:ℝ)+2)) (1/6:ℝ)) (by norm_num)
    calc (Qf n : ℝ) = ((Nat.log 2 (n+2) : ℕ) : ℝ)^2 := h1
      _ ≤ (Real.log ((n:ℝ)+2) / Real.log 2)^2 := sq_le_sq' (by linarith [hb0, hL0]) h2
      _ ≤ (((n:ℝ)+2)^(1/6:ℝ)/4)^2 := sq_le_sq' (by linarith [hb1, hb0]) h4
      _ = ((n:ℝ)+2)^(1/3:ℝ)/16 := by
          have hpos : 0 < ((n:ℝ)+2) := by linarith
          rw [div_pow, sq, ← Real.rpow_add hpos (1/6:ℝ) (1/6:ℝ),
            show (1:ℝ)/6 + 1/6 = 1/3 from by norm_num]
          norm_num
  have hHf : (Hf n : ℝ) = 256 * (Q1f n : ℝ) * (Qf n : ℝ) := by rw [Hf]; push_cast; ring
  have hnb : ((n:ℝ)+2)^(1/3:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ) := by
    have h1 : ((n:ℝ)+2) ≤ 8*(n:ℝ) := by
      have h : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
      linarith
    have h2 : ((n:ℝ)+2)^(1/3:ℝ) ≤ ((8:ℝ)*(n:ℝ))^(1/3:ℝ) :=
      Real.rpow_le_rpow (by linarith) h1 (by norm_num)
    have h3 : ((8:ℝ)*(n:ℝ))^(1/3:ℝ) = (8:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) :=
      Real.mul_rpow (by norm_num : 0 ≤ (8:ℝ)) (by linarith : 0 ≤ (n:ℝ))
    have h4 : (8:ℝ)^(1/3:ℝ) = 2 := by
      have h5 : (2:ℝ)^(3*(1/3:ℝ)) = ((2:ℝ)^(3:ℝ))^(1/3:ℝ) :=
        Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) 3 (1/3:ℝ)
      rw [show (3:ℝ)*(1/3:ℝ) = 1 from by norm_num, Real.rpow_one] at h5
      rw [show (8:ℝ) = (2:ℝ)^(3:ℝ) from by norm_num]
      exact h5.symm
    rw [h3, h4] at h2
    exact h2
  have hstep : (64:ℝ) * (n:ℝ)^(2/3:ℝ) < (n:ℝ) := by
    have hn3 : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hn0 _
    have ha : (2097152:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
      have h21 : ((2:ℝ)^(63:ℝ))^(1/3:ℝ) = (2:ℝ)^(21:ℝ) := by
        have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) 63 (1/3:ℝ)
        rw [show (63:ℝ)*(1/3:ℝ) = 21 from by norm_num] at h
        exact h.symm
      have h22 : (2:ℝ)^(21:ℝ) = 2097152 := by norm_num
      calc (2097152:ℝ) = (2:ℝ)^(21:ℝ) := by rw [h22]
        _ = ((2:ℝ)^(63:ℝ))^(1/3:ℝ) := by rw [h21]
        _ ≤ (n:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow
              (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) 63)
              (by
                have h63 := Real.rpow_natCast 2 63
                rw [show ((63:ℕ):ℝ) = (63:ℝ) from by norm_num] at h63
                rw [h63]
                exact_mod_cast hn) (by norm_num)
    have h64 : (64:ℝ) < (n:ℝ)^(1/3:ℝ) := lt_of_lt_of_le (by norm_num : (64:ℝ) < 2097152) ha
    calc (64:ℝ) * (n:ℝ)^(2/3:ℝ) < (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by
          exact mul_lt_mul_of_pos_right h64 hn3
      _ = (n:ℝ)^((1/3:ℝ) + (2/3:ℝ)) := (Real.rpow_add hn0 (1/3:ℝ) (2/3:ℝ)).symm
      _ = (n:ℝ) := by rw [show (1:ℝ)/3 + 2/3 = 1 from by norm_num, Real.rpow_one]
  have hexp2 : (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_add hn0 (1/3:ℝ) (1/3:ℝ)]
    congr 1
    norm_num
  calc (Hf n : ℝ) = 256 * (Q1f n : ℝ) * (Qf n : ℝ) := hHf
    _ ≤ 256 * (n:ℝ)^(1/3:ℝ) * (((n:ℝ)+2)^(1/3:ℝ)/16) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hQ1 (by norm_num : 0 ≤ (256:ℝ))) hlog
          (Nat.cast_nonneg (Qf n))
          (mul_nonneg (by norm_num : 0 ≤ (256:ℝ))
            (Real.rpow_nonneg (by linarith : 0 ≤ (↑n:ℝ)) (1/3:ℝ)))
    _ = 16 * (n:ℝ)^(1/3:ℝ) * ((n:ℝ)+2)^(1/3:ℝ) := by ring
    _ ≤ 16 * (n:ℝ)^(1/3:ℝ) * (2*(n:ℝ)^(1/3:ℝ)) := by
        exact mul_le_mul_of_nonneg_left hnb
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ)))
    _ = 32 * (n:ℝ)^(2/3:ℝ) := by rw [hexp2]; ring
    _ < (n:ℝ)/2 := by linarith [hstep]

/-- Both arms of an outer annulus lie in `[0,1]`: the centre `a/q` is a positive unit
fraction (`1 ≤ a ≤ q−1`, since `q > Q ≥ 1` and `a ⊥ q`) and the half-width `H/(qn)`
is below `1/q`.  Hence `[0,1]`-restricted integrals equal unrestricted arm integrals. -/
lemma outerAnnulus_subset_Icc (n q a : ℕ) (hn : 2^63 ≤ n) (hq : Qf n < q)
    (hcop : Nat.Coprime a q) (haq : a ≤ q) : outerAnnulus n q a ⊆ Set.Icc (0:ℝ) 1 := by
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hlogpos : (Nat.log 2 (n+2) : ℕ) ≠ 0 := by
    intro h0
    rw [Nat.log_eq_zero_iff] at h0
    rcases h0 with h3 | h3 <;> omega
  have hq1 : q ≠ 1 := fun heq => by
    rw [heq] at hq
    have h0 : (Nat.log 2 (n+2) : ℕ) = 0 := sq_eq_zero_iff.mp (Nat.lt_one_iff.mp hq)
    exact hlogpos h0
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      rw [Nat.coprime_zero_left] at hcop
      exact absurd hcop hq1
    · exact h
  have halt : a < q := by
    rcases lt_or_eq_of_le haq with h | h
    · exact h
    · subst h
      rw [Nat.coprime_self] at hcop
      exact absurd hcop hq1
  intro t ht
  obtain ⟨h1, h2⟩ := ht
  have hn2 : 2 ≤ n := le_trans (by norm_num : (2:ℕ) ≤ 2^63) hn
  have hn0 : 0 < (n:ℝ) := by
    have h : (0:ℕ) < n := lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hn2
    exact_mod_cast h
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hqpos
  have hHn : (Hf n : ℝ) < (n:ℝ) := lt_trans (Hf_lt_half n hn) (by linarith)
  have hHq : (Hf n : ℝ) / ((q:ℝ) * (n:ℝ)) < 1/(q:ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hq0 hn0) hq0]
    have hmul := mul_lt_mul_of_pos_right hHn hq0
    ring_nf at hmul ⊢
    exact hmul
  have hab : -((Hf n : ℝ)/((q:ℝ)*(n:ℝ))) ≤ t - (a:ℝ)/(q:ℝ)
      ∧ t - (a:ℝ)/(q:ℝ) ≤ (Hf n : ℝ)/((q:ℝ)*(n:ℝ)) := abs_le.mp h2
  have h5 : (1:ℝ)/(q:ℝ) ≤ (a:ℝ)/(q:ℝ) := by
    rw [div_le_div_iff_of_pos_right hq0]
    exact_mod_cast ha1
  have hlow : 0 < t := by
    have h4 : (a:ℝ)/(q:ℝ) - (Hf n : ℝ)/((q:ℝ)*(n:ℝ)) ≤ t := by linarith [hab.1]
    calc (0:ℝ) < 1/(q:ℝ) - (Hf n : ℝ)/((q:ℝ)*(n:ℝ)) := by linarith [hHq]
      _ ≤ (a:ℝ)/(q:ℝ) - (Hf n : ℝ)/((q:ℝ)*(n:ℝ)) := by linarith [h5]
      _ ≤ t := h4
  have hup : t ≤ 1 := by
    have h4 : t ≤ (a:ℝ)/(q:ℝ) + (Hf n : ℝ)/((q:ℝ)*(n:ℝ)) := by linarith [hab.2]
    have h6 : ((a:ℝ) + 1)/(q:ℝ) ≤ 1 := by
      rw [div_le_one hq0]
      exact_mod_cast (Nat.succ_le_of_lt halt)
    have hlt : t < 1 := calc t ≤ (a:ℝ)/(q:ℝ) + (Hf n : ℝ)/((q:ℝ)*(n:ℝ)) := h4
      _ < (a:ℝ)/(q:ℝ) + 1/(q:ℝ) := by linarith [hHq]
      _ = ((a:ℝ) + 1)/(q:ℝ) := by ring
      _ ≤ 1 := h6
    exact le_of_lt hlt
  exact ⟨le_of_lt hlow, hup⟩

end OuterGeometry

/-! ### Outer spacing: numerical bounds

Every spacing estimate below reduces to `512 * Qf n < Q1f n`, valid from `n ≥ 2^63`
onward via `log₂(n+2) ≤ (10/229)·(n+2)^{1/6}` (the ratio `x^{1/6}/log₂ x` is ≈ 22.99
at `2^63` and increasing) together with `(n+2)^{1/3} ≤ n^{1/3} + 2`. -/

section OuterSpacing

/-- Gap `(10/229)·x^{1/6} − log₂ x`, positive and increasing on `[2^63, ∞)`. -/
private noncomputable def logSixthGap229 (x : ℝ) : ℝ :=
  (10/229:ℝ) * x^(1/6:ℝ) - Real.log x / Real.log 2

lemma log2_le_tenth_229_sixth_root (x : ℝ) (hx : (2:ℝ)^(63:ℝ) ≤ x) :
    Real.log x / Real.log 2 ≤ (10/229:ℝ) * x^(1/6:ℝ) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog2half : 1/2 ≤ Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≠ 1)
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ from by norm_num, Real.log_inv] at h
    linarith
  have hpow2 : ((2:ℝ)^(63:ℝ))^(1/6:ℝ) = (2:ℝ)^((21:ℝ)/2) := by
    have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) 63 (1/6:ℝ)
    rw [show (63:ℝ)*(1/6:ℝ) = (21:ℝ)/2 from by norm_num] at h
    exact h.symm
  have h2half : (14427:ℝ)/10 < (2:ℝ)^((21:ℝ)/2) := by
    refine (sq_lt_sq₀ (by norm_num : 0 ≤ (14427:ℝ)/10)
      (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) ((21:ℝ)/2))).mp ?_
    have h1 : ((2:ℝ)^((21:ℝ)/2))^2 = (2:ℝ)^(21:ℝ) := by
      have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) ((21:ℝ)/2) ((2:ℕ):ℝ)
      rw [show ((21:ℝ)/2)*((2:ℕ):ℝ) = 21 from by norm_num] at h
      rw [Real.rpow_natCast] at h
      exact h.symm
    have h2 : (2:ℝ)^(21:ℝ) = 2097152 := by norm_num
    rw [h1, h2]
    norm_num
  have hg' : ∀ y : ℝ, 0 < y → HasDerivAt logSixthGap229
      ((10/229:ℝ)*(1/6:ℝ) * y^((1/6:ℝ) - 1) - 1/(y * Real.log 2)) y := by
    intro y hy0
    have hp1 : HasDerivAt (fun z : ℝ => z^(1/6:ℝ)) ((1/6:ℝ) * y^((1/6:ℝ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
    have hp2 : HasDerivAt (fun z : ℝ => (10/229:ℝ) * z^(1/6:ℝ))
        ((10/229:ℝ) * ((1/6:ℝ) * y^((1/6:ℝ) - 1))) y := hp1.const_mul (10/229:ℝ)
    have hl : HasDerivAt Real.log (1/y) y := by
      simpa using Real.hasDerivAt_log hy0.ne'
    have hp3 : HasDerivAt (fun z : ℝ => Real.log z / Real.log 2) ((1/y) / Real.log 2) y :=
      hl.div_const (Real.log 2)
    have hslope : (10/229:ℝ)*(1/6:ℝ) * y^((1/6:ℝ) - 1) - 1/(y * Real.log 2)
        = (10/229:ℝ) * ((1/6:ℝ) * y^((1/6:ℝ) - 1)) - (1/y) / Real.log 2 := by
      field_simp
    rw [hslope]
    exact hp2.sub hp3
  have hg'pos : ∀ y : ℝ, (2:ℝ)^(63:ℝ) < y → 0 < deriv logSixthGap229 y := by
    intro y hy
    have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) 63) hy
    have hy6 : (14427:ℝ)/10 < y^(1/6:ℝ) := by
      have h1 : ((2:ℝ)^(63:ℝ))^(1/6:ℝ) ≤ y^(1/6:ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) 63) (le_of_lt hy)
          (by norm_num)
      have h2 : (14427:ℝ)/10 < ((2:ℝ)^(63:ℝ))^(1/6:ℝ) := by rw [hpow2]; exact h2half
      linarith
    have hkey : (687:ℝ)/5 < y^(1/6:ℝ) * Real.log 2 := by
      have h3 : (14427:ℝ)/10 * (1/2:ℝ) ≤ y^(1/6:ℝ) * Real.log 2 := by
        refine mul_le_mul (le_of_lt hy6) hlog2half (by norm_num)
          (Real.rpow_nonneg (le_of_lt hy0) (1/6:ℝ))
      linarith
    rw [(hg' y hy0).deriv, Real.rpow_sub hy0 (1/6:ℝ) 1, Real.rpow_one, sub_pos]
    have hrw : (10/229:ℝ)*(1/6:ℝ) * (y^(1/6:ℝ)/y) = (5:ℝ) * y^(1/6:ℝ)/((687:ℝ)*y) := by
      field_simp
      ring
    rw [hrw]
    have hd1 : 0 < y * Real.log 2 := mul_pos hy0 hlog2pos
    have hd2 : 0 < (687:ℝ) * y := mul_pos (by norm_num) hy0
    rw [div_lt_div_iff₀ hd1 hd2]
    have h687 : (687:ℝ) < (5:ℝ) * (y^(1/6:ℝ) * Real.log 2) := by linarith
    have h5 := mul_lt_mul_of_pos_right h687 hy0
    ring_nf at h5 ⊢
    exact h5
  have hmono : StrictMonoOn logSixthGap229 (Set.Ici ((2:ℝ)^(63:ℝ))) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · intro x hx
      have hx0 : 0 < x := by
        have h1 : (0:ℝ) < (2:ℝ)^(63:ℝ) := Real.rpow_pos_of_pos (by norm_num) 63
        have h2 : (2:ℝ)^(63:ℝ) ≤ x := Set.mem_Ici.mp hx
        linarith
      exact ((hg' x hx0).differentiableAt).differentiableWithinAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hg'pos x hx
  have hg0 : 0 < logSixthGap229 ((2:ℝ)^(63:ℝ)) := by
    have h3 : Real.log ((2:ℝ)^(63:ℝ)) = 63 * Real.log 2 :=
      Real.log_rpow (by norm_num : 0 < (2:ℝ)) 63
    have h7 : (63 * Real.log 2) / Real.log 2 = 63 := by field_simp
    have h10 : (10:ℝ)/229 * (2:ℝ)^((21:ℝ)/2) > (10:ℝ)/229 * ((14427:ℝ)/10) := by
      apply mul_lt_mul_of_pos_left h2half (by norm_num : 0 < (10:ℝ)/229)
    rw [logSixthGap229, hpow2, h3, h7]
    linarith
  have hgx : 0 < logSixthGap229 x := by
    by_cases heq : x = (2:ℝ)^(63:ℝ)
    · rw [heq]; exact hg0
    · have hlt : (2:ℝ)^(63:ℝ) < x := lt_of_le_of_ne hx (Ne.symm heq)
      exact lt_trans hg0 (hmono (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr hx) hlt)
  rw [logSixthGap229] at hgx
  linarith

/-- The master spacing inequality: `512·Q(n) < Q₁(n)` for `n ≥ 2^63`.  At `2^63` the
left side is `512·3969 = 2032128` against `Q₁ = 2097152`, a margin of about `1.03`. -/
lemma five_twelve_Qf_lt_Q1f (n : ℕ) (hn : 2^63 ≤ n) : 512 * Qf n < Q1f n := by
  have hn2 : 2 ≤ n := le_trans (by norm_num : (2:ℕ) ≤ 2^63) hn
  have hn0 : 0 < (n:ℝ) := by
    have h : (0:ℕ) < n := lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hn2
    exact_mod_cast h
  have hpos2 : 0 < ((n:ℝ)+2) := by linarith
  have hn63 : (2:ℝ)^(63:ℝ) ≤ (n:ℝ) + 2 := by
    have h1' : ((2^63 : ℕ) : ℝ) ≤ (n:ℝ) + 2 := by
      exact_mod_cast (le_trans hn (Nat.le_add_right n 2))
    have h2' : ((2^63 : ℕ) : ℝ) = (2:ℝ)^(63:ℝ) := by norm_num
    rw [h2'] at h1'
    exact h1'
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : Real.log ((n:ℝ)+2) / Real.log 2 ≤ (10/229:ℝ) * ((n:ℝ)+2)^(1/6:ℝ) :=
    log2_le_tenth_229_sixth_root _ hn63
  have hL0 : 0 ≤ Real.log ((n:ℝ)+2) / Real.log 2 :=
    div_nonneg (le_of_lt (Real.log_pos (by linarith))) hlogpos.le
  have hx6 : 0 ≤ ((n:ℝ)+2)^(1/6:ℝ) := Real.rpow_nonneg (le_of_lt hpos2) (1/6:ℝ)
  have hnat : ((Nat.log 2 (n+2) : ℕ) : ℝ) ≤ Real.log ((n:ℝ)+2) / Real.log 2 := by
    have h3 := Real.natLog_le_logb (n+2) 2
    rw [← Real.log_div_log] at h3
    push_cast at h3
    exact h3
  have hQf : (Qf n : ℝ) ≤ (Real.log ((n:ℝ)+2) / Real.log 2)^2 := by
    have h1 : (Qf n : ℝ) = ((Nat.log 2 (n+2) : ℕ) : ℝ)^2 := by rw [Qf]; push_cast; ring
    rw [h1]
    exact sq_le_sq' (by linarith) hnat
  have hm : (2097152:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    have h21 : ((2:ℝ)^(63:ℝ))^(1/3:ℝ) = (2:ℝ)^(21:ℝ) := by
      have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) 63 (1/3:ℝ)
      rw [show (63:ℝ)*(1/3:ℝ) = 21 from by norm_num] at h
      exact h.symm
    have h22 : (2:ℝ)^(21:ℝ) = 2097152 := by norm_num
    calc (2097152:ℝ) = (2:ℝ)^(21:ℝ) := by rw [h22]
      _ = ((2:ℝ)^(63:ℝ))^(1/3:ℝ) := by rw [h21]
      _ ≤ (n:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow
            (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) 63)
            (by
              have h63 := Real.rpow_natCast 2 63
              rw [show ((63:ℕ):ℝ) = (63:ℝ) from by norm_num] at h63
              rw [h63]
              exact_mod_cast hn) (by norm_num)
  have hsub : ((n:ℝ)+2)^(1/3:ℝ) ≤ (n:ℝ)^(1/3:ℝ) + 2 := by
    have hb : 0 ≤ (n:ℝ)^(1/3:ℝ) + (2:ℝ)^(1/3:ℝ) :=
      add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ))
        (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (1/3:ℝ))
    have ha3 : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ) := by
      have h := Real.rpow_mul (Nat.cast_nonneg n) (1/3:ℝ) ((3:ℕ):ℝ)
      rw [show (1:ℝ)/3*((3:ℕ):ℝ) = 1 from by norm_num, Real.rpow_one] at h
      rw [Real.rpow_natCast] at h
      exact h.symm
    have hb3 : ((2:ℝ)^(1/3:ℝ))^3 = 2 := by
      have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) (1/3:ℝ) ((3:ℕ):ℝ)
      rw [show (1:ℝ)/3*((3:ℕ):ℝ) = 1 from by norm_num, Real.rpow_one] at h
      rw [Real.rpow_natCast] at h
      exact h.symm
    have hcub : (n:ℝ) + 2 ≤ ((n:ℝ)^(1/3:ℝ) + (2:ℝ)^(1/3:ℝ))^3 := by
      have hexp : ((n:ℝ)^(1/3:ℝ) + (2:ℝ)^(1/3:ℝ))^3
          = ((n:ℝ)^(1/3:ℝ))^3 + 3*((n:ℝ)^(1/3:ℝ))^2*(2:ℝ)^(1/3:ℝ)
            + 3*(n:ℝ)^(1/3:ℝ)*((2:ℝ)^(1/3:ℝ))^2 + ((2:ℝ)^(1/3:ℝ))^3 := by ring
      rw [hexp, ha3, hb3]
      linarith [mul_nonneg (sq_nonneg ((n:ℝ)^(1/3:ℝ))) (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (1/3:ℝ)),
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ)) (sq_nonneg ((2:ℝ)^(1/3:ℝ)))]
    have hiff := Real.rpow_le_rpow_iff (by linarith : 0 ≤ ((n:ℝ)+2)) (pow_nonneg hb (3:ℕ))
      (by norm_num : (0:ℝ) < 1/3)
    have h1 : ((n:ℝ)+2)^(1/3:ℝ) ≤ (((n:ℝ)^(1/3:ℝ) + (2:ℝ)^(1/3:ℝ))^3)^(1/3:ℝ) := hiff.mpr hcub
    have h2 : (((n:ℝ)^(1/3:ℝ) + (2:ℝ)^(1/3:ℝ))^3)^(1/3:ℝ) = (n:ℝ)^(1/3:ℝ) + (2:ℝ)^(1/3:ℝ) := by
      have h := Real.rpow_mul hb ((3:ℕ):ℝ) (1/3:ℝ)
      rw [show ((3:ℕ):ℝ) * (1/3:ℝ) = 1 from by norm_num, Real.rpow_one] at h
      rw [Real.rpow_natCast] at h
      exact h.symm
    rw [h2] at h1
    have h2le : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1:ℝ)/3 ≤ (1:ℝ))
      rw [show (2:ℝ)^(1:ℝ) = 2 from by rw [Real.rpow_one]] at h
      exact h
    linarith [h1, h2le]
  have hfinal : (512:ℝ) * (Qf n : ℝ) < (n:ℝ)^(1/3:ℝ) - 1 := by
    have hsq : (Real.log ((n:ℝ)+2) / Real.log 2)^2
        ≤ (100:ℝ)/52441 * ((n:ℝ)+2)^(1/3:ℝ) := by
      have h3 := sq_le_sq' (by linarith) hL
      have h4 : ((10:ℝ)/229 * ((n:ℝ)+2)^(1/6:ℝ))^2
          = (100:ℝ)/52441 * (((n:ℝ)+2)^(1/6:ℝ))^2 := by ring
      have h5 : (((n:ℝ)+2)^(1/6:ℝ))^2 = ((n:ℝ)+2)^(1/3:ℝ) := by
        have h := Real.rpow_mul (le_of_lt hpos2) (1/6:ℝ) ((2:ℕ):ℝ)
        rw [show (1:ℝ)/6*((2:ℕ):ℝ) = 1/3 from by norm_num] at h
        rw [Real.rpow_natCast] at h
        exact h.symm
      have h6 : ((10:ℝ)/229 * ((n:ℝ)+2)^(1/6:ℝ))^2
          = (100:ℝ)/52441 * ((n:ℝ)+2)^(1/3:ℝ) := by rw [h4, h5]
      linarith [h3.trans h6.le]
    have h1 : (512:ℝ) * (Qf n : ℝ) ≤ (51200:ℝ)/52441 * ((n:ℝ)+2)^(1/3:ℝ) := by
      exact le_trans (mul_le_mul_of_nonneg_left hQf (by norm_num)) (by linarith [hsq])
    have h2 : (51200:ℝ)/52441 * (((n:ℝ)+2)^(1/3:ℝ)) < (n:ℝ)^(1/3:ℝ) - 1 := by
      have h3 : (51200:ℝ)/52441 * ((n:ℝ)^(1/3:ℝ) + 2) < (n:ℝ)^(1/3:ℝ) - 1 := by
        linarith
      linarith [hsub]
    linarith [h1, h2]
  have h5 : (n:ℝ)^(1/3:ℝ) - 1 < (Q1f n : ℝ) := by
    have h6 : (n:ℝ)^(1/3:ℝ) < (Q1f n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  exact_mod_cast lt_trans hfinal h5

lemma Qf_lt_Q1f (n : ℕ) (hn : 2^63 ≤ n) : Qf n < Q1f n := by
  have h := five_twelve_Qf_lt_Q1f n hn
  have h0 : 0 ≤ Qf n := Nat.cast_nonneg _
  linarith

lemma four_lt_Q1f (n : ℕ) (hn : 2^63 ≤ n) : 4 < Q1f n := by
  have hM : (2097152:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    have h21 : ((2:ℝ)^(63:ℝ))^(1/3:ℝ) = (2:ℝ)^(21:ℝ) := by
      have h := Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) 63 (1/3:ℝ)
      rw [show (63:ℝ)*(1/3:ℝ) = 21 from by norm_num] at h
      exact h.symm
    have h22 : (2:ℝ)^(21:ℝ) = 2097152 := by norm_num
    calc (2097152:ℝ) = (2:ℝ)^(21:ℝ) := by rw [h22]
      _ = ((2:ℝ)^(63:ℝ))^(1/3:ℝ) := by rw [h21]
      _ ≤ (n:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow
            (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) 63)
            (by
              have h63 := Real.rpow_natCast 2 63
              rw [show ((63:ℕ):ℝ) = (63:ℝ) from by norm_num] at h63
              rw [h63]
              exact_mod_cast hn) (by norm_num)
  have h1 : (5:ℕ) ≤ Q1f n := Nat.le_floor (by linarith)
  linarith

lemma Q1f_cubic_le (n : ℕ) : (Q1f n)^3 ≤ n := by
  have h1 : (Q1f n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ))
  have h2 : 0 ≤ (Q1f n : ℝ) := Nat.cast_nonneg _
  have h3 : (Q1f n : ℝ)^3 ≤ ((n:ℝ)^(1/3:ℝ))^3 := by
    have h4 := Real.rpow_le_rpow h2 h1 (by norm_num : 0 ≤ ((3:ℕ):ℝ))
    rw [Real.rpow_natCast, Real.rpow_natCast] at h4
    exact h4
  have h4 : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ) := by
    have h := Real.rpow_mul (Nat.cast_nonneg n) (1/3:ℝ) ((3:ℕ):ℝ)
    rw [show (1:ℝ)/3*((3:ℕ):ℝ) = 1 from by norm_num, Real.rpow_one] at h
    rw [Real.rpow_natCast] at h
    exact h.symm
  have h5 : (Q1f n : ℝ)^3 = ((Q1f n)^3 : ℕ) := by rw [Nat.cast_pow]
  rw [h5, h4] at h3
  exact_mod_cast h3

end OuterSpacing

/-! ### Outer spacing: fraction separation and pairwise-disjoint disks

Every arc/disjointness estimate reduces to `512·Q < Q₁`.  The three workhorse bounds
are `H·(Q+Q₁) < n`, `2·H·Q₁ < n` and `Q₁·(H + Q·n^{1/6}) < n`. -/

section OuterDisjoint

lemma Hf_add_lt (n : ℕ) (hn : 2^63 ≤ n) :
    (Hf n : ℝ) * ((Qf n : ℝ) + (Q1f n : ℝ)) < (n:ℝ) := by
  have h512 := five_twelve_Qf_lt_Q1f n hn
  have hcub := Q1f_cubic_le n
  have hq : (0:ℝ) ≤ (Qf n : ℝ) := Nat.cast_nonneg _
  have h512r : (512:ℝ) * (Qf n : ℝ) < (Q1f n : ℝ) := by exact_mod_cast h512
  have hcubr : (Q1f n : ℝ)^3 ≤ (n:ℝ) := by exact_mod_cast hcub
  have hq1pos : (4:ℝ) < (Q1f n : ℝ) := by
    have h := four_lt_Q1f n hn
    exact_mod_cast h
  have hp : (0:ℝ) < (Q1f n : ℝ) := by linarith
  have hsq : (0:ℝ) < (Q1f n : ℝ)^2 := pow_pos hp 2
  have h1 : (256:ℝ) * (Q1f n : ℝ)^2 * (Qf n : ℝ) < (Q1f n : ℝ)^3 / 2 := by
    have h5 : (512:ℝ) * (Qf n : ℝ) * (Q1f n : ℝ)^2 < (Q1f n : ℝ) * (Q1f n : ℝ)^2 :=
      mul_lt_mul_of_pos_right h512r hsq
    nlinarith
  have h2 : (256:ℝ) * (Q1f n : ℝ) * (Qf n : ℝ)^2 < (Q1f n : ℝ)^3 / 2 := by
    have hq2 : (Qf n : ℝ) ≤ (Q1f n : ℝ) := by
      have h := Qf_lt_Q1f n hn
      exact_mod_cast (le_of_lt h)
    have hle1 : (Qf n : ℝ) * (Qf n : ℝ) ≤ (Q1f n : ℝ) * (Qf n : ℝ) :=
      mul_le_mul_of_nonneg_right hq2 hq
    have hle2 : (256:ℝ) * (Q1f n : ℝ) * ((Qf n : ℝ) * (Qf n : ℝ))
        ≤ (256:ℝ) * (Q1f n : ℝ) * ((Q1f n : ℝ) * (Qf n : ℝ)) :=
      mul_le_mul_of_nonneg_left hle1 (mul_nonneg (by norm_num) hp.le)
    nlinarith [hle2, h1]
  have hHf : (Hf n : ℝ) = 256 * (Q1f n : ℝ) * (Qf n : ℝ) := by rw [Hf]; push_cast; ring
  rw [hHf]
  nlinarith [hcubr, h1, h2]

lemma Hf_two_Q1_lt (n : ℕ) (hn : 2^63 ≤ n) :
    (2:ℝ) * (Hf n : ℝ) * (Q1f n : ℝ) < (n:ℝ) := by
  have h512 := five_twelve_Qf_lt_Q1f n hn
  have hcubr : ((Q1f n : ℝ))^3 ≤ (n:ℝ) := by exact_mod_cast (Q1f_cubic_le n)
  have h512r : (512:ℝ) * (Qf n : ℝ) < (Q1f n : ℝ) := by exact_mod_cast h512
  have hq1pos : (4:ℝ) < (Q1f n : ℝ) := by
    have h := four_lt_Q1f n hn
    exact_mod_cast h
  have hp : (0:ℝ) < (Q1f n : ℝ) := by linarith
  have hsq : (0:ℝ) < (Q1f n : ℝ)^2 := pow_pos hp 2
  have hHf : (Hf n : ℝ) = 256 * (Q1f n : ℝ) * (Qf n : ℝ) := by rw [Hf]; push_cast; ring
  have h1 : (512:ℝ) * (Qf n : ℝ) * (Q1f n : ℝ)^2 < (Q1f n : ℝ) * (Q1f n : ℝ)^2 :=
    mul_lt_mul_of_pos_right h512r hsq
  rw [hHf]
  nlinarith [hcubr, h1]

lemma Q1_Hf_Qf_sixth_lt (n : ℕ) (hn : 2^63 ≤ n) :
    (Q1f n : ℝ) * ((Hf n : ℝ) + (Qf n : ℝ) * (n:ℝ)^(1/6:ℝ)) < (n:ℝ) := by
  have h512 := five_twelve_Qf_lt_Q1f n hn
  have hcubr : ((Q1f n : ℝ))^3 ≤ (n:ℝ) := by exact_mod_cast (Q1f_cubic_le n)
  have hq1pos : (4:ℝ) < (Q1f n : ℝ) := by
    have h := four_lt_Q1f n hn
    exact_mod_cast h
  have h512r : (512:ℝ) * (Qf n : ℝ) < (Q1f n : ℝ) := by exact_mod_cast h512
  have hHf : (Hf n : ℝ) = 256 * (Q1f n : ℝ) * (Qf n : ℝ) := by rw [Hf]; push_cast; ring
  have hx : (0:ℝ) ≤ (Q1f n : ℝ) := Nat.cast_nonneg _
  have hp : (0:ℝ) < (Q1f n : ℝ) := by linarith
  have hsq : (0:ℝ) < (Q1f n : ℝ)^2 := pow_pos hp 2
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have h : (0:ℕ) < n := lt_of_lt_of_le (by norm_num : 0 < 2^63) hn
    exact_mod_cast h
  have h1 : (256:ℝ) * (Q1f n : ℝ)^2 * (Qf n : ℝ) < (Q1f n : ℝ)^3 / 2 := by
    have h5 : (512:ℝ) * (Qf n : ℝ) * (Q1f n : ℝ)^2 < (Q1f n : ℝ) * (Q1f n : ℝ)^2 :=
      mul_lt_mul_of_pos_right h512r hsq
    nlinarith
  have hroot : (2:ℝ) * (Q1f n : ℝ)^2 * (n:ℝ)^(1/6:ℝ) < (n:ℝ) := by
    have hmono : ((Q1f n : ℝ)^3)^(5/6:ℝ) ≤ (n:ℝ)^(5/6:ℝ) := by
      have h0 : (0:ℝ) ≤ (Q1f n : ℝ)^3 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_nonneg hx ((3:ℕ):ℝ)
      exact Real.rpow_le_rpow h0 hcubr (by norm_num)
    have hconv : ((Q1f n : ℝ)^3)^(5/6:ℝ) = (Q1f n : ℝ)^2 * (Q1f n : ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hx ((3:ℕ):ℝ) (5/6:ℝ),
        show ((3:ℕ):ℝ) * (5/6:ℝ) = ((2:ℕ):ℝ) + (1:ℝ)/2 from by norm_num,
        Real.rpow_add hp ((2:ℕ):ℝ) ((1:ℝ)/2)]
    have hsqrt : (2:ℝ) < (Q1f n : ℝ)^(1/2:ℝ) := by
      refine lt_of_mul_self_lt_mul_self₀ (Real.rpow_nonneg hx (1/2:ℝ)) ?_
      rw [← Real.rpow_add hp ((1:ℝ)/2) ((1:ℝ)/2),
        show (1:ℝ)/2 + (1:ℝ)/2 = 1 from by norm_num, Real.rpow_one,
        show (2:ℝ) * (2:ℝ) = 4 from by norm_num]
      linarith
    have hkey : (2:ℝ) * (Q1f n : ℝ)^2 < (n:ℝ)^(5/6:ℝ) := by
      have hstep1 : (2:ℝ) * (Q1f n : ℝ)^2 < (Q1f n : ℝ)^2 * (Q1f n : ℝ)^(1/2:ℝ) := by
        have h := mul_lt_mul_of_pos_right hsqrt hsq
        rwa [mul_comm ((Q1f n : ℝ)^(1/2:ℝ)) ((Q1f n : ℝ)^2)] at h
      rw [← hconv] at hstep1
      exact lt_of_lt_of_le hstep1 hmono
    have hstep : (2:ℝ) * (Q1f n : ℝ)^2 * (n:ℝ)^(1/6:ℝ)
        < (n:ℝ)^(5/6:ℝ) * (n:ℝ)^(1/6:ℝ) :=
      mul_lt_mul_of_pos_right hkey (Real.rpow_pos_of_pos hnpos (1/6:ℝ))
    rw [← Real.rpow_add hnpos (5/6:ℝ) (1/6:ℝ),
      show (5:ℝ)/6 + (1:ℝ)/6 = 1 from by norm_num, Real.rpow_one] at hstep
    exact hstep
  have h2 : (Q1f n : ℝ) * (Qf n : ℝ) * (n:ℝ)^(1/6:ℝ) < (n:ℝ)/2 := by
    have hq2 : (Qf n : ℝ) ≤ (Q1f n : ℝ) := by
      have h := Qf_lt_Q1f n hn
      exact_mod_cast (le_of_lt h)
    have hle1 : (Q1f n : ℝ) * (Qf n : ℝ) ≤ (Q1f n : ℝ) * (Q1f n : ℝ) :=
      mul_le_mul_of_nonneg_left hq2 hx
    have hle2 : (Q1f n : ℝ) * (Qf n : ℝ) * (n:ℝ)^(1/6:ℝ)
        ≤ (Q1f n : ℝ) * (Q1f n : ℝ) * (n:ℝ)^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hn0 (1/6:ℝ))
    have hroot' : (2:ℝ) * (Q1f n : ℝ) * (Q1f n : ℝ) * (n:ℝ)^(1/6:ℝ) < (n:ℝ) := by
      have h2' : (2:ℝ) * (Q1f n : ℝ)^2 = (2:ℝ) * (Q1f n : ℝ) * (Q1f n : ℝ) := by ring
      rw [h2'] at hroot
      exact hroot
    linarith
  have h3 : (256:ℝ) * (Q1f n : ℝ)^2 * (Qf n : ℝ) < (n:ℝ)/2 := by
    have h5 : (512:ℝ) * (Qf n : ℝ) * (Q1f n : ℝ)^2 < (Q1f n : ℝ) * (Q1f n : ℝ)^2 :=
      mul_lt_mul_of_pos_right h512r hsq
    have h6 : (256:ℝ) * (Q1f n : ℝ)^2 * (Qf n : ℝ) < (Q1f n : ℝ)^3 / 2 := by
      nlinarith
    nlinarith [hcubr, h6]
  rw [hHf]
  nlinarith [h2, h3]

end OuterDisjoint

/-! ### Outer spacing: fraction separation and pairwise-disjoint disks

Distinct rationals with positive denominators are separated by `1/(qq')`, so the
width-`H/(qn)` disks around Farey fractions with `q ≤ Q₁` are pairwise disjoint
once `2·H·Q₁ < n`. -/

section OuterDisk

/-- Distinct rationals with positive denominators differ by at least `1/(qq')`. -/
lemma one_div_mul_le_abs_sub_frac (q q' a a' : ℕ) (hq : 0 < q) (hq' : 0 < q')
    (hne : (a:ℝ)/(q:ℝ) ≠ (a':ℝ)/(q':ℝ)) :
    1 / ((q:ℝ) * (q':ℝ)) ≤ |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)| := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hq0' : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq'
  have hqz : (q:ℝ) ≠ 0 := by linarith
  have hq'z : (q':ℝ) ≠ 0 := by linarith
  have hqq : (0:ℝ) < (q:ℝ)*(q':ℝ) := mul_pos hq0 hq0'
  have hne' : a * q' ≠ a' * q := by
    intro heq
    apply hne
    have e1 : ((a:ℝ)/(q:ℝ)) * ((q:ℝ)*(q':ℝ)) = (a:ℝ)*(q':ℝ) := by
      rw [← mul_assoc, div_mul_cancel₀ (a:ℝ) hqz]
    have e2 : ((a':ℝ)/(q':ℝ)) * ((q:ℝ)*(q':ℝ)) = (a':ℝ)*(q:ℝ) := by
      rw [mul_comm (q:ℝ) (q':ℝ), ← mul_assoc, div_mul_cancel₀ (a':ℝ) hq'z]
    have hcross : ((a:ℝ)/(q:ℝ)) * ((q:ℝ)*(q':ℝ)) = ((a':ℝ)/(q':ℝ)) * ((q:ℝ)*(q':ℝ)) := by
      rw [e1, e2]
      exact_mod_cast heq
    exact mul_right_cancel₀ hqq.ne' hcross
  have hexpand : ((a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)) * ((q:ℝ)*(q':ℝ))
      = (a:ℝ)*(q':ℝ) - (a':ℝ)*(q:ℝ) := by
    field_simp
  have hexpand2 : ((a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)) * ((q:ℝ)*(q':ℝ))
      = (((a*q' : ℕ) : ℝ)) - (((a'*q : ℕ) : ℝ)) := by
    rw [hexpand, ← Nat.cast_mul, ← Nat.cast_mul]
  have hint : (((a*q' : ℕ) : ℝ)) - (((a'*q : ℕ) : ℝ))
      = (((a*q' - a'*q : ℤ)) : ℝ) := by
    push_cast
    ring
  have hk0 : ((a*q' - a'*q : ℤ) : ℤ) ≠ 0 := by
    intro hzz
    apply hne'
    have h1 : (((a*q' : ℕ) : ℤ)) = (((a'*q : ℕ) : ℤ)) := by
      push_cast
      linarith
    exact Int.natCast_inj.mp h1
  have habs : |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)| * ((q:ℝ)*(q':ℝ))
      = |(((a*q' - a'*q : ℤ)) : ℝ)| := by
    rw [← hint, ← hexpand2, abs_mul, abs_of_pos hqq]
  have h1le : (1:ℝ) ≤ |(((a*q' - a'*q : ℤ)) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk0
  rw [div_le_iff₀ hqq]
  linarith

/-- The full width-`H/(qn)` disk around the Farey fraction `a/q`. -/
noncomputable def outerDisk (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a:ℝ)/(q:ℝ)| ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ))}

/-- Full disks around distinct Farey fractions with `q, q' ≤ Q₁` are disjoint. -/
lemma outerDisk_disjoint (n : ℕ) (hn : 2^63 ≤ n) (q q' a a' : ℕ)
    (hq1 : 1 ≤ q) (hq1' : 1 ≤ q') (hqQ : q ≤ Q1f n) (hqQ' : q' ≤ Q1f n)
    (hne : (a:ℝ)/(q:ℝ) ≠ (a':ℝ)/(q':ℝ)) :
    Disjoint (outerDisk n q a) (outerDisk n q' a') := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  simp only [outerDisk, Set.mem_ofPred_eq] at ht1 ht2
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
  have hq0' : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq1'
  have hqz : (q:ℝ) ≠ 0 := by linarith
  have hq'z : (q':ℝ) ≠ 0 := by linarith
  have hn0 : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2^63) hn
  have hnz : (n:ℝ) ≠ 0 := by linarith
  have hqn : (q:ℝ)*(n:ℝ) ≠ 0 := mul_ne_zero hqz hnz
  have hq'n : (q':ℝ)*(n:ℝ) ≠ 0 := mul_ne_zero hq'z hnz
  have hqq : (0:ℝ) < (q:ℝ)*(q':ℝ) := mul_pos hq0 hq0'
  have hden : (0:ℝ) < (q:ℝ)*(q':ℝ)*(n:ℝ) := mul_pos hqq hn0
  have htri : |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)|
      ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + (Hf n:ℝ)/((q':ℝ)*(n:ℝ)) := by
    have h1 : (a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)
        = ((a:ℝ)/(q:ℝ) - t) + (t - (a':ℝ)/(q':ℝ)) := by linarith
    rw [h1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_sub_comm ((a:ℝ)/(q:ℝ)) t]
    linarith
  have hbound : (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + (Hf n:ℝ)/((q':ℝ)*(n:ℝ))
      < 1/((q:ℝ)*(q':ℝ)) := by
    have htwo := Hf_two_Q1_lt n hn
    have hsum : ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + (Hf n:ℝ)/((q':ℝ)*(n:ℝ))) * ((q:ℝ)*(q':ℝ)*(n:ℝ))
        = (Hf n:ℝ)*((q:ℝ)+(q':ℝ)) := by
      field_simp
      ring
    have h2 : q + q' ≤ 2 * Q1f n := by omega
    have h3 : ((q:ℝ)+(q':ℝ)) ≤ (2:ℝ)*(Q1f n:ℝ) := by exact_mod_cast h2
    have hH0 : (0:ℝ) ≤ (Hf n:ℝ) := Nat.cast_nonneg _
    have hlt : ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + (Hf n:ℝ)/((q':ℝ)*(n:ℝ))) * ((q:ℝ)*(q':ℝ)*(n:ℝ))
        < (n:ℝ) := by
      calc ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + (Hf n:ℝ)/((q':ℝ)*(n:ℝ))) * ((q:ℝ)*(q':ℝ)*(n:ℝ))
          = (Hf n:ℝ)*((q:ℝ)+(q':ℝ)) := hsum
        _ ≤ (Hf n:ℝ)*((2:ℝ)*(Q1f n:ℝ)) := mul_le_mul_of_nonneg_left h3 hH0
        _ = (2:ℝ)*(Hf n:ℝ)*(Q1f n:ℝ) := by ring
        _ < (n:ℝ) := htwo
    have hstep : ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + (Hf n:ℝ)/((q':ℝ)*(n:ℝ)))
        < (n:ℝ)/(((q:ℝ)*(q':ℝ))*(n:ℝ)) := (lt_div_iff₀ hden).mpr hlt
    have hconv : ((n:ℝ)) / (((q:ℝ)*(q':ℝ))*(n:ℝ)) = 1/((q:ℝ)*(q':ℝ)) := by
      rw [mul_comm ((q:ℝ)*(q':ℝ)) ((n:ℝ)), div_mul_eq_div_div, div_self hnz, one_div]
    rw [hconv] at hstep
    exact hstep
  have hsp := one_div_mul_le_abs_sub_frac q q' a a' (Nat.lt_of_succ_le hq1)
    (Nat.lt_of_succ_le hq1') hne
  exact absurd (hsp.trans htri) (not_le.mpr hbound)

end OuterDisk

/-! ### Outer union: `remainder ∖ inner` is the disjoint union of outer annuli -/

section OuterUnion

/-- Coprime fractions in lowest terms are unique: if `a/q = a'/q'` with `a ⊥ q`,
`a' ⊥ q'` and `q, q' > 0`, then `q = q'` and `a = a'`. -/
lemma eq_of_coprime_frac_eq {q a q' a' : ℕ} (hq0 : 0 < q) (hq0' : 0 < q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (heq : (a:ℝ)/(q:ℝ) = (a':ℝ)/(q':ℝ)) : q = q' ∧ a = a' := by
  have hq0r : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq0
  have hq0'r : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq0'
  have hqz : (q:ℝ) ≠ 0 := by linarith
  have hq'z : (q':ℝ) ≠ 0 := by linarith
  have hcross : (a:ℝ)*(q':ℝ) = (a':ℝ)*(q:ℝ) := by
    have e1 : ((a:ℝ)/(q:ℝ)) * ((q:ℝ)*(q':ℝ)) = (a:ℝ)*(q':ℝ) := by
      rw [← mul_assoc, div_mul_cancel₀ (a:ℝ) hqz]
    have e2 : ((a':ℝ)/(q':ℝ)) * ((q:ℝ)*(q':ℝ)) = (a':ℝ)*(q:ℝ) := by
      rw [mul_comm (q:ℝ) (q':ℝ), ← mul_assoc, div_mul_cancel₀ (a':ℝ) hq'z]
    rw [← e1, ← e2, heq]
  have hnat : a * q' = a' * q := by exact_mod_cast hcross
  have hd1 : q ∣ q' := by
    have hprod : q ∣ q' * a := by
      rw [mul_comm q' a, hnat, mul_comm a' q]
      exact ⟨a', rfl⟩
    exact (Nat.Coprime.dvd_mul_right (k := q) (n := a) (m := q')
      (Nat.coprime_comm.mp hcop)).mp hprod
  have hd2 : q' ∣ q := by
    have hprod : q' ∣ q * a' := by
      rw [mul_comm q a', ← hnat, mul_comm a q']
      exact ⟨a, rfl⟩
    exact (Nat.Coprime.dvd_mul_right (k := q') (n := a') (m := q)
      (Nat.coprime_comm.mp hcop')).mp hprod
  have hqeq := Nat.dvd_antisymm hd1 hd2
  rw [← hqeq] at hnat
  exact ⟨hqeq, Nat.eq_of_mul_eq_mul_right hq0 hnat⟩

/-- A point of the outer annulus of `a/q` is farther than `B/(q'n)` from any *different*
Farey fraction `a'/q'`, provided `H·q' + B·q < n`. -/
lemma annulus_excludes_ne (n : ℕ) (hn : 2^63 ≤ n) (q a q' a' : ℕ)
    (hq0 : 0 < q) (hq0' : 0 < q') (hq1 : q ≤ Q1f n)
    (hne : (a:ℝ)/(q:ℝ) ≠ (a':ℝ)/(q':ℝ))
    (t : ℝ) (hclose : |t - (a:ℝ)/(q:ℝ)| ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
    (B : ℝ) (hrad' : |t - (a':ℝ)/(q':ℝ)| ≤ B/((q':ℝ)*(n:ℝ)))
    (hbound : (Hf n:ℝ)*(q':ℝ) + B*(q:ℝ) < (n:ℝ)) : False := by
  have hq0r : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq0
  have hq0'r : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq0'
  have hn0 : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2^63) hn
  have hnz : (n:ℝ) ≠ 0 := by linarith
  have hsp := one_div_mul_le_abs_sub_frac q q' a a' hq0 hq0' hne
  have htri : |(a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)|
      ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + B/((q':ℝ)*(n:ℝ)) := by
    have h2 : (a:ℝ)/(q:ℝ) - (a':ℝ)/(q':ℝ)
        = ((a:ℝ)/(q:ℝ) - t) + (t - (a':ℝ)/(q':ℝ)) := by linarith
    rw [h2]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_sub_comm ((a:ℝ)/(q:ℝ)) t]
    linarith
  have hlt : (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + B/((q':ℝ)*(n:ℝ)) < 1/((q:ℝ)*(q':ℝ)) := by
    have hcross : ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + B/((q':ℝ)*(n:ℝ))) * ((q:ℝ)*(q':ℝ)*(n:ℝ))
        = (Hf n:ℝ)*(q':ℝ) + B*(q:ℝ) := by
      field_simp
    have hden : (0:ℝ) < (q:ℝ)*(q':ℝ)*(n:ℝ) := mul_pos (mul_pos hq0r hq0'r) hn0
    have hstep : ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) + B/((q':ℝ)*(n:ℝ))) * ((q:ℝ)*(q':ℝ)*(n:ℝ))
        < (n:ℝ) := by
      rw [hcross]
      exact hbound
    have hconv : ((n:ℝ)) / (((q:ℝ)*(q':ℝ))*(n:ℝ)) = 1/((q:ℝ)*(q':ℝ)) := by
      rw [mul_comm ((q:ℝ)*(q':ℝ)) ((n:ℝ)), div_mul_eq_div_div, div_self hnz, one_div]
    have h2 := (lt_div_iff₀ hden).mpr hstep
    rw [hconv] at h2
    exact h2
  linarith

/-- Exclusion of a competing fraction: either the fractions coincide (and the coprime
witnesses force `q' = q`, `a' = a`, contradicting `hsame`), or the spacing bound
`1/(qq') ≤ |a/q − a'/q'|` combined with `H·q' + B·q < n` gives a contradiction. -/
lemma annulus_excludes (n : ℕ) (hn : 2^63 ≤ n) (q a q' a' : ℕ)
    (hq0 : 0 < q) (_hqQ : Qf n < q) (hq1 : q ≤ Q1f n) (hcop : Nat.Coprime a q)
    (hq0' : 0 < q') (_hq1' : 1 ≤ q') (hcop' : Nat.Coprime a' q')
    (t : ℝ) (hclose : |t - (a:ℝ)/(q:ℝ)| ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
    (B : ℝ) (hrad' : |t - (a':ℝ)/(q':ℝ)| ≤ B/((q':ℝ)*(n:ℝ)))
    (hbound : (Hf n:ℝ)*(q':ℝ) + B*(q:ℝ) < (n:ℝ))
    (hsame : q' = q → a' = a → False) : False := by
  by_cases hne : (a:ℝ)/(q:ℝ) = (a':ℝ)/(q':ℝ)
  · obtain ⟨hqq, haa⟩ := eq_of_coprime_frac_eq hq0 hq0' hcop hcop' hne
    exact hsame hqq.symm haa.symm
  · exact annulus_excludes_ne n hn q a q' a' hq0 hq0' hq1 hne t hclose B hrad' hbound

/-- Index set of outer annuli: coprime pairs `(q, a)` with `Q < q ≤ Q₁` and `a ≤ q`. -/
noncomputable def outerIndex (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (Qf n + 1) (Q1f n)).biUnion fun q =>
    ((Finset.range (q + 1)).filter fun a => Nat.Coprime a q).image fun a => (q, a)

lemma mem_outerIndex_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ outerIndex n ↔ Qf n < p.1 ∧ p.1 ≤ Q1f n ∧ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1 := by
  rcases p with ⟨q, a⟩
  unfold outerIndex
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨q', ⟨hq1, hq2⟩, a', ⟨hr, hcop⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hq1, hq2, Nat.lt_succ_iff.mp hr, hcop⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨q, ⟨h1, h2⟩, a, ⟨by omega, h4⟩, ⟨rfl, rfl⟩⟩

/-- **Outer union.** For `n ≥ 2^63`, the outer target `remainder ∖ inner` is exactly the
union of the outer annuli over coprime pairs with `Q < q ≤ Q₁`. -/
lemma remainder_inner_eq_outer_union (n : ℕ) (hn : 2^63 ≤ n) :
    remainderRegion n \ innerRegion n = ⋃ p ∈ outerIndex n, outerAnnulus n p.1 p.2 := by
  ext t
  constructor
  · rintro ⟨hrem, hinner⟩
    rw [remainder_eq] at hrem
    obtain ⟨hwide, hnot⟩ := hrem
    unfold wideArcsRegion at hwide
    obtain ⟨q, a, hq1, hq2, ha, hcop, hrad⟩ := hwide
    have hqQ : Qf n < q := by
      by_contra hle
      exact hnot (Or.inr ⟨q, a, hq1, le_of_not_gt hle, ha, hcop, hrad⟩)
    have hidx : (q, a) ∈ outerIndex n :=
      mem_outerIndex_iff.mpr ⟨hqQ, hq2, ha, hcop⟩
    refine Set.mem_iUnion.mpr ⟨(q, a), Set.mem_iUnion.mpr ⟨hidx, ?_⟩⟩
    unfold outerAnnulus
    refine ⟨?_, hrad⟩
    by_contra hle
    exact hinner ⟨q, a, hq1, hq2, ha, hcop, le_of_not_gt hle⟩
  · intro hmem
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hidx, ht'⟩ := Set.mem_iUnion.mp hp
    rw [mem_outerIndex_iff] at hidx
    obtain ⟨hqQ, hqQ1, ha, hcop⟩ := hidx
    unfold outerAnnulus at ht'
    obtain ⟨hlow, hhigh⟩ := ht'
    have hlogpos : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hQ0 : 0 < Qf n := by
      unfold Qf
      rw [pow_two]
      exact Nat.mul_pos hlogpos hlogpos
    have hq0 : 0 < p.1 := lt_trans hQ0 hqQ
    have hq1 : 1 ≤ p.1 := Nat.succ_le_of_lt hq0
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2^63) hn
    -- the three exclusion bounds
    have hH0 : (0:ℝ) ≤ (Hf n:ℝ) := Nat.cast_nonneg _
    have hQ0r : (0:ℝ) ≤ (Qf n:ℝ) := Nat.cast_nonneg _
    have hQ1r : (0:ℝ) ≤ (Q1f n:ℝ) := Nat.cast_nonneg _
    have hQH : (Qf n:ℝ) ≤ (Hf n:ℝ) := by
      have hHf : (Hf n:ℝ) = 256 * (Q1f n:ℝ) * (Qf n:ℝ) := by rw [Hf]; push_cast; ring
      have hone : 1 ≤ (Q1f n:ℝ) := by
        exact_mod_cast le_trans (by norm_num : (1:ℕ) ≤ 4) (four_lt_Q1f n hn).le
      rw [hHf]
      nlinarith
    have hqQ1r : p.1 ≤ (Q1f n:ℝ) := by exact_mod_cast hqQ1
    -- arcs exclusion: radius Q/(q'n), q' ≤ Q
    have hnotarcs : t ∉ arcsRegion n := by
      intro hmem
      unfold arcsRegion at hmem
      obtain ⟨q', a', hq1', hq2', ha', hcop', hrad'⟩ := hmem
      have hq0' : 0 < q' := Nat.lt_of_succ_le hq1'
      have hB : (Hf n:ℝ)*(q':ℝ) + (Qf n:ℝ)*(p:ℕ×ℕ).1 < (n:ℝ) := by
        have ht1 : (Hf n:ℝ)*(q':ℝ) ≤ (Hf n:ℝ)*(Qf n:ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hq2') hH0
        have ht2 : (Qf n:ℝ)*(p:ℕ×ℕ).1 ≤ (Hf n:ℝ)*(Q1f n:ℝ) := by
          calc (Qf n:ℝ)*(p:ℕ×ℕ).1 ≤ (Qf n:ℝ)*(Q1f n:ℝ) := mul_le_mul_of_nonneg_left hqQ1r hQ0r
            _ ≤ (Hf n:ℝ)*(Q1f n:ℝ) := mul_le_mul_of_nonneg_right hQH hQ1r
        have hadd := Hf_add_lt n hn
        have hexp : (Hf n:ℝ)*((Qf n:ℝ)+(Q1f n:ℝ))
            = (Hf n:ℝ)*(Qf n:ℝ) + (Hf n:ℝ)*(Q1f n:ℝ) := by ring
        rw [hexp] at hadd
        linarith
      exact annulus_excludes n hn p.1 p.2 q' a' hq0 hqQ hqQ1 hcop hq0' hq1' hcop' t hhigh
        (Qf n:ℝ) hrad' hB
        (fun hqq _ => absurd (hqq ▸ hq2') (Nat.not_le.mpr hqQ))
    -- lowWide exclusion: radius H/(q'n), q' ≤ Q
    have hnotlow : t ∉ lowWideArcsRegion n := by
      intro hmem
      unfold lowWideArcsRegion at hmem
      obtain ⟨q', a', hq1', hq2', ha', hcop', hrad'⟩ := hmem
      have hq0' : 0 < q' := Nat.lt_of_succ_le hq1'
      have hB : (Hf n:ℝ)*(q':ℝ) + (Hf n:ℝ)*(p:ℕ×ℕ).1 < (n:ℝ) := by
        have ht1 : (Hf n:ℝ)*(q':ℝ) ≤ (Hf n:ℝ)*(Qf n:ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hq2') hH0
        have ht2 : (Hf n:ℝ)*(p:ℕ×ℕ).1 ≤ (Hf n:ℝ)*(Q1f n:ℝ) :=
          mul_le_mul_of_nonneg_left hqQ1r hH0
        have hadd := Hf_add_lt n hn
        have hexp : (Hf n:ℝ)*((Qf n:ℝ)+(Q1f n:ℝ))
            = (Hf n:ℝ)*(Qf n:ℝ) + (Hf n:ℝ)*(Q1f n:ℝ) := by ring
        rw [hexp] at hadd
        linarith
      exact annulus_excludes n hn p.1 p.2 q' a' hq0 hqQ hqQ1 hcop hq0' hq1' hcop' t hhigh
        (Hf n:ℝ) hrad' hB
        (fun hqq _ => absurd (hqq ▸ hq2') (Nat.not_le.mpr hqQ))
    -- inner exclusion: radius Q n^{1/6}/(q'n), q' ≤ Q₁
    have hnotinner : t ∉ innerRegion n := by
      intro hmem
      unfold innerRegion at hmem
      obtain ⟨q', a', hq1', hq2', ha', hcop', hrad'⟩ := hmem
      have hq0' : 0 < q' := Nat.lt_of_succ_le hq1'
      have hB : (Hf n:ℝ)*(q':ℝ) + ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ))*(p:ℕ×ℕ).1 < (n:ℝ) := by
        have ht1 : (Hf n:ℝ)*(q':ℝ) ≤ (Hf n:ℝ)*(Q1f n:ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hq2') hH0
        have ht2 : ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ))*(p:ℕ×ℕ).1
            ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*(Q1f n:ℝ) :=
          mul_le_mul_of_nonneg_left hqQ1r (mul_nonneg hQ0r
            (Real.rpow_nonneg (Nat.cast_nonneg n) (1/6:ℝ)))
        have hadd := Q1_Hf_Qf_sixth_lt n hn
        have hexp : (Q1f n:ℝ)*((Hf n:ℝ) + (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ))
            = (Hf n:ℝ)*(Q1f n:ℝ) + (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*(Q1f n:ℝ) := by ring
        rw [hexp] at hadd
        linarith
      have hsamer : q' = p.1 → a' = p.2 → False := by
        intro hqq haa
        rw [hqq, haa] at hrad'
        exact absurd hrad' (not_le.mpr hlow)
      exact annulus_excludes n hn p.1 p.2 q' a' hq0 hqQ hqQ1 hcop hq0' hq1' hcop' t hhigh
        ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)) hrad' hB hsamer
    refine ⟨?_, hnotinner⟩
    rw [remainder_eq]
    exact ⟨⟨p.1, p.2, hq1, hqQ1, ha, hcop, hhigh⟩, fun hmem => hmem.elim hnotarcs hnotlow⟩

end OuterUnion

/-! ### Outer Phi: oscillatory integrals over the outer annulus union -/

section OuterPhi

/-- Unweighted oscillatory set integral `∫₀¹ 1_S(t)·GE(j·t) dt`. -/
noncomputable def annInt (j : ℤ) (S : Set ℝ) : ℂ :=
  intervalIntegral (fun t => S.indicator (fun t' => GE ((j:ℝ)*t')) t) 0 1
    MeasureTheory.volume

lemma continuous_GE_int_mul (j : ℤ) : Continuous (fun t => GE ((j:ℝ)*t)) :=
  continuous_GE.comp (continuous_const.mul continuous_id)

/-- Additivity of `annInt` over disjoint measurable sets. -/
lemma annInt_add (j : ℤ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) : annInt j (A ∪ B) = annInt j A + annInt j B := by
  have hphi : Continuous (fun t => GE ((j:ℝ)*t)) := continuous_GE_int_mul j
  have hint1 := intervalIntegrable_indicator_continuous hphi hA
  have hint2 := intervalIntegrable_indicator_continuous hphi hB
  have hpt : Set.EqOn (fun t => (A ∪ B).indicator (fun t' => GE ((j:ℝ)*t')) t)
      (fun t => A.indicator (fun t' => GE ((j:ℝ)*t')) t
        + B.indicator (fun t' => GE ((j:ℝ)*t')) t)
      (Set.uIcc (0:ℝ) 1) := by
    intro t _
    show (A ∪ B).indicator (fun t' => GE ((j:ℝ)*t')) t
      = A.indicator (fun t' => GE ((j:ℝ)*t')) t + B.indicator (fun t' => GE ((j:ℝ)*t')) t
    by_cases h1 : t ∈ A
    · by_cases h2 : t ∈ B
      · exact absurd h1 (fun h1' => Set.disjoint_left.mp hd h1' h2)
      · rw [Set.indicator_of_mem (Set.mem_union_left _ h1), Set.indicator_of_mem h1,
          Set.indicator_of_notMem h2, add_zero]
    · by_cases h2 : t ∈ B
      · rw [Set.indicator_of_mem (Set.mem_union_right _ h2), Set.indicator_of_notMem h1,
          Set.indicator_of_mem h2, zero_add]
      · rw [Set.indicator_of_notMem (by simp [h1, h2] : t ∉ A ∪ B),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_add]
  unfold annInt
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hint1 hint2]

lemma annInt_empty (j : ℤ) : annInt j (∅ : Set ℝ) = 0 := by
  unfold annInt
  have h0 : (fun t => (∅ : Set ℝ).indicator (fun t' => GE ((j:ℝ)*t')) t)
      = fun _ => (0 : ℂ) := by
    funext t; simp
  rw [h0, intervalIntegral.integral_zero]

/-- Additivity of `annInt` over finite disjoint unions. -/
lemma annInt_biUnion_disjoint (j : ℤ) {ι : Type*} [DecidableEq ι] (S : ι → Set ℝ)
    (s : Finset ι) (hS : ∀ i ∈ s, MeasurableSet (S i))
    (hd : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → Disjoint (S i) (S i')) :
    annInt j (⋃ i ∈ s, S i) = ∑ i ∈ s, annInt j (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hu : (⋃ i ∈ (∅ : Finset ι), S i) = (∅ : Set ℝ) := by simp
    rw [hu, annInt_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    have hiS : MeasurableSet (S i) := hS i (Finset.mem_insert_self i s)
    have hsU : MeasurableSet (⋃ j' ∈ s, S j') :=
      Finset.measurableSet_biUnion s (fun j' hj => hS j' (Finset.mem_insert_of_mem hj))
    have hdisj : Disjoint (S i) (⋃ j' ∈ s, S j') := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_iUnion] at ht2
      obtain ⟨j', hj', htj⟩ := ht2
      exact (Set.disjoint_left.mp
        (hd i (Finset.mem_insert_self i s) j' (Finset.mem_insert_of_mem hj')
          (fun hji => hi (hji ▸ hj'))) ht1 htj)
    have hrest : ∀ j' ∈ s, MeasurableSet (S j') :=
      fun j' hj => hS j' (Finset.mem_insert_of_mem hj)
    have hhd : ∀ j' ∈ s, ∀ k ∈ s, j' ≠ k → Disjoint (S j') (S k) := fun j' hj k hk hjk =>
      hd j' (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    rw [Finset.set_biUnion_insert, annInt_add j hiS hsU hdisj, ih hrest hhd, Finset.sum_insert hi]

/-- Integrands agreeing a.e. on `(a,b]` have equal integrals over `a..b` (for `a ≤ b`). -/
lemma integral_congr_ae_interval {φ ψ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc a b → φ t = ψ t) :
    (∫ t in a..b, φ t) = (∫ t in a..b, ψ t) :=
  intervalIntegral.integral_congr_ae' hae (by
    rw [MeasureTheory.ae_iff]
    have hE : Set.Ioc b a = (∅ : Set ℝ) := Set.Ioc_eq_empty (by linarith)
    simp [hE])

/-- Integrands agreeing a.e. on `(0,1]` have equal integrals over `0..1`. -/
lemma integral_congr_ae_unit {φ ψ : ℝ → ℂ}
    (hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc (0:ℝ) 1 → φ t = ψ t) :
    (∫ t in (0:ℝ)..1, φ t) = (∫ t in (0:ℝ)..1, ψ t) :=
  integral_congr_ae_interval (by norm_num) hae

/-- An a.e. statement on `(a,b]` whose failure set lies in a finite set. -/
lemma ae_interval_of_finite_bad {P : ℝ → Prop} {a b : ℝ} {bad : Set ℝ} (hbad : bad.Finite)
    (h : ∀ t ∈ Set.Ioc a b, t ∉ bad → P t) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc a b → P t := by
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_ (hbad.measure_zero MeasureTheory.volume)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  push_neg at ht
  obtain ⟨htab, hnq⟩ := ht
  by_contra hnb
  exact hnq (h t htab hnb)

/-- For `0 ≤ u ≤ v ≤ 1`, the indicator integral of the open arm `(u,v)` over `[0,1]`
equals the interval integral over `[u,v]`. -/
lemma integral_Ioo_arm (φ : ℝ → ℂ) (u v : ℝ) (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hφ : Continuous φ) :
    (∫ t in (0:ℝ)..1, (Set.Ioo u v).indicator φ t) = (∫ t in u..v, φ t) := by
  classical
  have hint : IntervalIntegrable (fun t => (Set.Ioo u v).indicator φ t)
      MeasureTheory.volume (0:ℝ) 1 :=
    intervalIntegrable_indicator_continuous hφ measurableSet_Ioo
  have hu1 : Set.uIcc (0:ℝ) u ⊆ Set.uIcc (0:ℝ) 1 := by
    intro x hx
    rw [Set.uIcc_of_le hu] at hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ⟨hx.1, le_trans hx.2 (le_trans huv hv)⟩
  have hu11 : Set.uIcc u (1:ℝ) ⊆ Set.uIcc (0:ℝ) 1 := by
    intro x hx
    rw [Set.uIcc_of_le (le_trans huv hv)] at hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ⟨le_trans hu hx.1, hx.2⟩
  have hvmid : Set.uIcc u v ⊆ Set.uIcc (0:ℝ) 1 := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ⟨le_trans hu hx.1, le_trans hx.2 hv⟩
  have hv1 : Set.uIcc v (1:ℝ) ⊆ Set.uIcc (0:ℝ) 1 := by
    intro x hx
    rw [Set.uIcc_of_le hv] at hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ⟨le_trans (le_trans hu huv) hx.1, hx.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hu1)
    (hint.mono_set hu11)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hvmid)
    (hint.mono_set hv1)
  have hleft : (∫ t in (0:ℝ)..u, (Set.Ioo u v).indicator φ t) = 0 := by
    have hpt : ∀ t ∈ Set.uIcc (0:ℝ) u, (Set.Ioo u v).indicator φ t = (0:ℂ) := by
      intro t ht
      rw [Set.uIcc_of_le hu] at ht
      have hnot : t ∉ Set.Ioo u v := by
        intro hmem
        have h1 : u < t := hmem.1
        have h2 : t < v := hmem.2
        have h3 : t ≤ u := ht.2
        linarith
      exact Set.indicator_of_notMem hnot φ
    rw [intervalIntegral.integral_congr (f := fun t => (Set.Ioo u v).indicator φ t)
      (g := fun _ => (0:ℂ)) hpt, intervalIntegral.integral_zero]
  have hright : (∫ t in v..(1:ℝ), (Set.Ioo u v).indicator φ t) = 0 := by
    have hpt : ∀ t ∈ Set.uIcc v (1:ℝ), (Set.Ioo u v).indicator φ t = (0:ℂ) := by
      intro t ht
      rw [Set.uIcc_of_le hv] at ht
      have hnot : t ∉ Set.Ioo u v := by
        intro hmem
        have h1 : u < t := hmem.1
        have h2 : t < v := hmem.2
        have h3 : v ≤ t := ht.1
        linarith
      exact Set.indicator_of_notMem hnot φ
    rw [intervalIntegral.integral_congr (f := fun t => (Set.Ioo u v).indicator φ t)
      (g := fun _ => (0:ℂ)) hpt, intervalIntegral.integral_zero]
  have hmid : (∫ t in u..v, (Set.Ioo u v).indicator φ t) = (∫ t in u..v, φ t) := by
    refine integral_congr_ae_interval huv ?_
    refine ae_interval_of_finite_bad (Set.Finite.insert u (Set.finite_singleton v)) (by
      intro t htv hnb
      simp only [Set.mem_Ioc] at htv
      have h1 : u < t := htv.1
      have h2 : t ≤ v := htv.2
      have hne : t ≠ v := fun heq => hnb (by simp [heq])
      exact Set.indicator_of_mem (show t ∈ Set.Ioo u v from
        ⟨h1, lt_of_le_of_ne h2 hne⟩) φ)
  calc (∫ t in (0:ℝ)..1, (Set.Ioo u v).indicator φ t)
      = (∫ t in (0:ℝ)..u, (Set.Ioo u v).indicator φ t)
          + (∫ t in u..(1:ℝ), (Set.Ioo u v).indicator φ t) := hsplit.symm
    _ = (∫ t in (0:ℝ)..u, (Set.Ioo u v).indicator φ t)
          + ((∫ t in u..v, (Set.Ioo u v).indicator φ t)
              + (∫ t in v..(1:ℝ), (Set.Ioo u v).indicator φ t)) := by
        rw [hsplit2]
    _ = (∫ t in u..v, φ t) := by rw [hleft, hright, hmid]; ring

/-- Half-open arm `[u, v)` has the same integral as the open arm `(u, v)`. -/
lemma integral_Ico_arm (φ : ℝ → ℂ) (u v : ℝ) (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hφ : Continuous φ) :
    (∫ t in (0:ℝ)..1, (Set.Ico u v).indicator φ t) = (∫ t in u..v, φ t) := by
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc (0:ℝ) 1 →
      (Set.Ico u v).indicator φ t = (Set.Ioo u v).indicator φ t := by
    refine ae_interval_of_finite_bad (Set.finite_singleton u) (by
      intro t _ht01 hnb
      by_cases hmem : t ∈ Set.Ico u v
      · have hu2 : u ≠ t := fun he => hnb (by rw [he]; simp)
        have hioo : t ∈ Set.Ioo u v := ⟨lt_of_le_of_ne hmem.1 hu2, hmem.2⟩
        rw [Set.indicator_of_mem hmem φ, Set.indicator_of_mem hioo φ]
      · have hnot : t ∉ Set.Ioo u v := fun hmem' => hmem ⟨le_of_lt hmem'.1, hmem'.2⟩
        rw [Set.indicator_of_notMem hmem φ, Set.indicator_of_notMem hnot φ])
  rw [integral_congr_ae_unit hae]
  exact integral_Ioo_arm φ u v huv hu hv hφ

/-- Half-open arm `(u, v]` has the same integral as the open arm `(u, v)`. -/
lemma integral_Ioc_arm (φ : ℝ → ℂ) (u v : ℝ) (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hφ : Continuous φ) :
    (∫ t in (0:ℝ)..1, (Set.Ioc u v).indicator φ t) = (∫ t in u..v, φ t) := by
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc (0:ℝ) 1 →
      (Set.Ioc u v).indicator φ t = (Set.Ioo u v).indicator φ t := by
    refine ae_interval_of_finite_bad (Set.finite_singleton v) (by
      intro t _ht01 hnb
      by_cases hmem : t ∈ Set.Ioc u v
      · have hv2 : t ≠ v := fun he => hnb (by rw [he]; simp)
        have hioo : t ∈ Set.Ioo u v := ⟨hmem.1, lt_of_le_of_ne hmem.2 hv2⟩
        rw [Set.indicator_of_mem hmem φ, Set.indicator_of_mem hioo φ]
      · have hnot : t ∉ Set.Ioo u v := fun hmem' => hmem ⟨hmem'.1, le_of_lt hmem'.2⟩
        rw [Set.indicator_of_notMem hmem φ, Set.indicator_of_notMem hnot φ])
  rw [integral_congr_ae_unit hae]
  exact integral_Ioo_arm φ u v huv hu hv hφ

/-- `y < |x|` in terms of one-sided bounds. -/
lemma abs_gt_iff' (x y : ℝ) : y < |x| ↔ x < -y ∨ y < x := by
  have h : y < |x| ↔ ¬(|x| ≤ y) := by
    constructor
    · intro h1 h2; linarith
    · intro h1; exact lt_of_not_ge h1
  rw [h, abs_le, not_and_or, not_le, not_le]

/-- The annulus `{h' < |t-c| ≤ H'}` is the union of the two half-open arms. -/
lemma annulus_set_eq (c H' h' : ℝ) (hh' : 0 ≤ h') (hHh : h' ≤ H') :
    ({t : ℝ | h' < |t - c| ∧ |t - c| ≤ H'} : Set ℝ)
      = Set.Ico (c - H') (c - h') ∪ Set.Ioc (c + h') (c + H') := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, abs_gt_iff', abs_le]
  constructor
  · rintro ⟨(h1 | h1), h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨Or.inl (by linarith), ⟨by linarith, ?_⟩⟩
      have hH := hHh
      have hh := hh'
      linarith
    · refine ⟨Or.inr (by linarith), ⟨?_, by linarith⟩⟩
      have hH := hHh
      have hh := hh'
      linarith

/-- The oscillatory integral over an annulus is the sum of the two arm integrals. -/
lemma integral_annulus_arms (φ : ℝ → ℂ) (c H' h' : ℝ)
    (hh' : 0 ≤ h') (hHh : h' ≤ H') (h0 : 0 ≤ c - H') (h1 : c + H' ≤ 1)
    (hφ : Continuous φ) :
    (∫ t in (0:ℝ)..1, ({t : ℝ | h' < |t - c| ∧ |t - c| ≤ H'}).indicator φ t)
      = (∫ t in (c - H')..(c - h'), φ t) + (∫ t in (c + h')..(c + H'), φ t) := by
  classical
  rw [annulus_set_eq c H' h' hh' hHh]
  have hmeas1 : MeasurableSet (Set.Ico (c - H') (c - h')) := measurableSet_Ico
  have hmeas2 : MeasurableSet (Set.Ioc (c + h') (c + H')) := measurableSet_Ioc
  have hdisj : Disjoint (Set.Ico (c - H') (c - h')) (Set.Ioc (c + h') (c + H')) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [Set.mem_Ico, Set.mem_Ioc] at h1 h2
    linarith
  have hpt : Set.EqOn
      (fun t => (Set.Ico (c - H') (c - h') ∪ Set.Ioc (c + h') (c + H')).indicator φ t)
      (fun t => (Set.Ico (c - H') (c - h')).indicator φ t
        + (Set.Ioc (c + h') (c + H')).indicator φ t)
      (Set.uIcc (0:ℝ) 1) := fun t _ => congrFun (Set.indicator_union_of_disjoint hdisj φ) t
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add
      (intervalIntegrable_indicator_continuous hφ hmeas1)
      (intervalIntegrable_indicator_continuous hφ hmeas2)]
  rw [integral_Ico_arm φ (c - H') (c - h') (by linarith) h0 (by linarith) hφ,
    integral_Ioc_arm φ (c + h') (c + H') (by linarith) (by linarith) h1 hφ]

lemma Qf_pos (n : ℕ) : 0 < Qf n := by
  unfold Qf
  rw [pow_two]
  exact Nat.mul_pos (Nat.log_pos (by norm_num) (by omega))
    (Nat.log_pos (by norm_num) (by omega))

/-- The inner annulus radius is bounded by the outer one: `Q·n^{1/6} ≤ H`. -/
lemma Qf_sixth_le_Hf (n : ℕ) (hn : 2^63 ≤ n) :
    (Qf n:ℝ) * (n:ℝ)^(1/6:ℝ) ≤ (Hf n:ℝ) := by
  have hQf : (0:ℝ) < (Qf n:ℝ) := by exact_mod_cast Qf_pos n
  have hQ1 : (1:ℝ) ≤ (Q1f n:ℝ) :=
    le_trans (by norm_num : (1:ℝ) ≤ 4) (by exact_mod_cast (four_lt_Q1f n hn).le)
  have hcub : (n:ℝ)^(1/3:ℝ) < (Q1f n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hn2 : (2:ℕ) ≤ n := le_trans (by norm_num : (2:ℕ) ≤ 2^63) hn
  have hn1 : (1:ℝ) ≤ (n:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2) (by exact_mod_cast hn2)
  have hsixth : (n:ℝ)^(1/6:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h2 : (n:ℝ)^(1/3:ℝ) ≤ 2*(Q1f n:ℝ) := by linarith
  have hHf : (Hf n:ℝ) = 256*(Q1f n:ℝ)*(Qf n:ℝ) := by rw [Hf]; push_cast; ring
  have hprod : (0:ℝ) ≤ (Q1f n:ℝ)*(Qf n:ℝ) :=
    mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hQ1) (le_of_lt hQf)
  calc (Qf n:ℝ) * (n:ℝ)^(1/6:ℝ) ≤ (Qf n:ℝ) * (n:ℝ)^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_left hsixth (le_of_lt hQf)
    _ ≤ (Qf n:ℝ) * (2*(Q1f n:ℝ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hQf)
    _ = 2*((Q1f n:ℝ)*(Qf n:ℝ)) := by ring
    _ ≤ 256*((Q1f n:ℝ)*(Qf n:ℝ)) := by nlinarith
    _ = (Hf n:ℝ) := by rw [hHf]; ring

lemma measurableSet_outerAnnulus (n q a : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    MeasurableSet (outerAnnulus n q a) := by
  have hqn1 : (0:ℝ) < (q:ℝ)*(n:ℝ) :=
    mul_pos (by exact_mod_cast hq)
      (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn))
  have hh' : 0 ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (le_of_lt hqn1)
  have hHh : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by
    have hinv : (0:ℝ) < 1/((q:ℝ)*(n:ℝ)) := div_pos zero_lt_one hqn1
    have h := Qf_sixth_le_Hf n hn
    calc (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))
        = (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ) * (1/((q:ℝ)*(n:ℝ))) := by ring
      _ ≤ (Hf n:ℝ) * (1/((q:ℝ)*(n:ℝ))) := mul_le_mul_of_nonneg_right h (le_of_lt hinv)
      _ = (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by ring
  unfold outerAnnulus
  rw [annulus_set_eq ((a:ℝ)/q) ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
    ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) hh' hHh]
  exact measurableSet_Ico.union measurableSet_Ioc

/-- The coprime residues in `range (q+1)` are exactly those in `range q` (for `2 ≤ q`). -/
lemma filter_coprime_range_succ (q : ℕ) (hq : 2 ≤ q) :
    (Finset.range (q+1)).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  apply Finset.ext
  intro a
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, hcop⟩
    refine ⟨?_, hcop⟩
    by_contra hge
    push_neg at hge
    have haq : a = q := by omega
    rw [haq, Nat.coprime_self] at hcop
    omega
  · rintro ⟨h1, hcop⟩
    exact ⟨by omega, hcop⟩

/-- The twisted character sum over reduced residues equals the Ramanujan sum. -/
lemma sum_GE_eq_csum (q m : ℕ) (hq : 2 ≤ q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), GE ((m:ℝ)*a/q))
      = csum q m := by
  classical
  unfold csum
  refine Finset.sum_bij (i := fun a _ => q - a) (hi := ?_) (i_inj := ?_) (i_surj := ?_)
    (h := ?_)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨halt, hcop⟩ := ha
    have hapos : 0 < a := by
      by_contra h0
      push_neg at h0
      have ha0 : a = 0 := by omega
      rw [ha0, Nat.coprime_zero_left] at hcop
      omega
    refine ⟨?_, (Nat.coprime_self_sub_left (le_of_lt halt)).mpr hcop⟩
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hblt, hbcop⟩ := hb
    have hbpos : 0 < b := by
      by_contra h0
      push_neg at h0
      have hb0 : b = 0 := by omega
      rw [hb0, Nat.coprime_zero_left] at hbcop
      omega
    refine ⟨q - b, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (Nat.coprime_self_sub_left (le_of_lt hblt)).mpr hbcop⟩
    · show q - (q - b) = b
      omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨halt, _⟩ := ha
    have hcast : ((q - a:ℕ):ℝ) = (q:ℝ) - (a:ℝ) := Nat.cast_sub (by omega)
    have hq0 : ((q:ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkey : -((m:ℝ))*((q - a:ℕ):ℝ)/((q:ℝ)) = (m:ℝ)*a/(q:ℝ) + (-(m:ℝ)) := by
      rw [hcast]
      field_simp [hq0]
      ring
    rw [hkey, ← GE_add, GE_neg, GE_nat_eq_one, inv_one, mul_one]

/-- Twisted character sum over reduced residues for an integer frequency. -/
lemma sum_GE_int_eq_csum (q : ℕ) (hq : 2 ≤ q) (j : ℤ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), GE ((j:ℝ)*a/q))
      = csum q j.natAbs := by
  by_cases hj : 0 ≤ j
  · have habs : ((j.natAbs:ℕ):ℝ) = (j:ℝ) := by
      have h1 : ((j.natAbs:ℕ):ℤ) = j := Int.natAbs_of_nonneg hj
      rw [show ((j.natAbs:ℕ):ℝ) = (((j.natAbs:ℕ):ℤ):ℝ) from
        (Int.cast_natCast (R := ℝ) j.natAbs).symm, h1]
    rw [← sum_GE_eq_csum q j.natAbs hq, habs]
  · have hjlt : j < 0 := by omega
    have habs : (j:ℝ) = -(((j.natAbs:ℕ):ℝ)) := by
      have h2 : (j.natAbs : ℤ) = -j := by
        rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : (0:ℤ) ≤ -j)]
      have hcast' : ((j.natAbs:ℕ):ℝ) = ((j.natAbs:ℤ):ℝ) :=
        (Int.cast_natCast (R := ℝ) j.natAbs).symm
      rw [hcast', ← Int.cast_neg, Int.cast_inj, h2, neg_neg]
    unfold csum
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [habs]

/-- The inner annulus radius is at most the outer one (same denominator). -/
lemma annulus_radii_le (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by
  have hqn1 : (0:ℝ) < (q:ℝ)*(n:ℝ) :=
    mul_pos (by exact_mod_cast hq)
      (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn))
  have hinv : (0:ℝ) < 1/((q:ℝ)*(n:ℝ)) := div_pos zero_lt_one hqn1
  have h := Qf_sixth_le_Hf n hn
  calc (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))
      = (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ) * (1/((q:ℝ)*(n:ℝ))) := by ring
    _ ≤ (Hf n:ℝ) * (1/((q:ℝ)*(n:ℝ))) := mul_le_mul_of_nonneg_right h (le_of_lt hinv)
    _ = (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by ring

/-! ### Outer annulus integrals: from arms to the Ramanujan-weighted sinc -/

section OuterAnnulusInt

/-- A coprime residue of a modulus `q ≥ 2` is positive. -/
private lemma coprime_left_pos {a q : ℕ} (hcop : Nat.Coprime a q) (hq : 2 ≤ q) : 0 < a := by
  by_contra h
  push_neg at h
  have h0 : a = 0 := by omega
  rw [h0, Nat.coprime_zero_left] at hcop
  omega

/-- The restricted kernel integral over a single outer annulus equals the sum of the two
arm integrals (inner radius `Q·n^{1/6}/(qn)`, outer radius `H/(qn)`). -/
lemma annInt_outerAnnulus (n : ℕ) (hn : 2^63 ≤ n) (j : ℤ) (q a : ℕ)
    (hq : 0 < q) (ha : 0 < a) (halt : a < q) :
    annInt j (outerAnnulus n q a)
      = (∫ t in (a:ℝ)/q - (Hf n:ℝ)/((q:ℝ)*(n:ℝ))..
          (a:ℝ)/q - (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)), GE ((j:ℝ)*t))
        + (∫ t in (a:ℝ)/q + (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))..
          (a:ℝ)/q + (Hf n:ℝ)/((q:ℝ)*(n:ℝ)), GE ((j:ℝ)*t)) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hn0 : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have hqn0 : (0:ℝ) < (q:ℝ)*(n:ℝ) := mul_pos hq0 hn0
  have hh' : 0 ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (le_of_lt hqn0)
  have hHh : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) :=
    annulus_radii_le n q hn hq
  have hHf : (Hf n:ℝ) < (a:ℝ)*(n:ℝ) := by
    have h1' : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have h2' : (Hf n:ℝ) < (n:ℝ)/2 := Hf_lt_half n hn
    have h3' : (n:ℝ)/2 ≤ (a:ℝ)*(n:ℝ) := by nlinarith
    linarith
  have h0 : 0 ≤ (a:ℝ)/(q:ℝ) - (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by
    have heq : (a:ℝ)/(q:ℝ) - (Hf n:ℝ)/((q:ℝ)*(n:ℝ))
        = ((a:ℝ)*(n:ℝ) - (Hf n:ℝ))/((q:ℝ)*(n:ℝ)) := by
      field_simp
    rw [heq]
    exact div_nonneg (by linarith) (le_of_lt hqn0)
  have h1 : (a:ℝ)/(q:ℝ) + (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1 := by
    have heq : (a:ℝ)/(q:ℝ) + (Hf n:ℝ)/((q:ℝ)*(n:ℝ))
        = ((a:ℝ)*(n:ℝ) + (Hf n:ℝ))/((q:ℝ)*(n:ℝ)) := by
      field_simp
    rw [heq, div_le_one hqn0]
    have hHf2 : (Hf n:ℝ) < (n:ℝ)/2 := Hf_lt_half n hn
    have hmul : (a:ℝ)*(n:ℝ) + (n:ℝ) ≤ (q:ℝ)*(n:ℝ) := by
      have h1'' : ((a:ℝ) + 1) * (n:ℝ) ≤ (q:ℝ)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_iff_add_one_le.mp halt) (by linarith)
      rw [add_mul, one_mul] at h1''
      linarith
    linarith
  unfold annInt outerAnnulus
  exact integral_annulus_arms (fun t => GE ((j:ℝ)*t)) ((a:ℝ)/(q:ℝ)) ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
    ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) hh' hHh h0 h1 (continuous_GE_int_mul j)

/-- Summing the restricted kernel over the annuli of one modulus collapses to the
Ramanujan sum `c_q(j)` times the sinc-type factor of the bridge. -/
lemma annInt_outerAnnulus_sum (n : ℕ) (hn : 2^63 ≤ n) (j : ℤ) (q : ℕ) (hq : Qf n < q) :
    (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        annInt j (outerAnnulus n q a))
      = csum q j.natAbs
        * ((if j = 0 then
              2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) - (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))
            else
              (Real.sin (2 * Real.pi * j * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                  - Real.sin (2 * Real.pi * j * ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))))
                / (Real.pi * j) : ℝ) : ℂ) := by
  have hq2 : 2 ≤ q := by
    have h1 : 1 ≤ Qf n := Qf_pos n
    omega
  have hq0 : (0:ℝ) < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have hqn0 : (0:ℝ) < (q:ℝ)*(n:ℝ) := mul_pos hq0 hn0
  have hh' : 0 ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (le_of_lt hqn0)
  have hHh := annulus_radii_le n q hn (by omega)
  rw [filter_coprime_range_succ q hq2]
  have hcongr :
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), annInt j (outerAnnulus n q a))
        = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ((∫ t in (a:ℝ)/q - (Hf n:ℝ)/((q:ℝ)*(n:ℝ))..
                (a:ℝ)/q - (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)), GE ((j:ℝ)*t))
              + ∫ t in (a:ℝ)/q + (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))..
                (a:ℝ)/q + (Hf n:ℝ)/((q:ℝ)*(n:ℝ)), GE ((j:ℝ)*t))) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    exact annInt_outerAnnulus n hn j q a (by omega) (coprime_left_pos ha.2 hq2) ha.1
  rw [hcongr, annulus_sum_bridge q j _ _ (by omega) hh' hHh, sum_GE_int_eq_csum q hq2 j]

/-- Outer annuli for distinct index pairs are disjoint: they sit inside the pairwise
disjoint outer disks around distinct Farey fractions. -/
lemma outerAnnulus_disjoint (n : ℕ) (hn : 2^63 ≤ n) (p p' : ℕ × ℕ)
    (hp : p ∈ outerIndex n) (hp' : p' ∈ outerIndex n) (hne : p ≠ p') :
    Disjoint (outerAnnulus n p.1 p.2) (outerAnnulus n p'.1 p'.2) := by
  obtain ⟨hQ, hQ1, _, hcop⟩ := mem_outerIndex_iff.mp hp
  obtain ⟨hQ', hQ1', _, hcop'⟩ := mem_outerIndex_iff.mp hp'
  have hq1 : 1 ≤ p.1 := lt_of_le_of_lt (Nat.zero_le _) hQ
  have hq1' : 1 ≤ p'.1 := lt_of_le_of_lt (Nat.zero_le _) hQ'
  have hq2 : 2 ≤ p.1 := by
    have h1 : 1 ≤ Qf n := Qf_pos n
    omega
  have hq2' : 2 ≤ p'.1 := by
    have h1 : 1 ≤ Qf n := Qf_pos n
    omega
  have hcop'' : Nat.Coprime p.2 p.1 := hcop
  have hcop''' : Nat.Coprime p'.2 p'.1 := hcop'
  have hfrac : (p.2:ℝ)/(p.1:ℝ) ≠ (p'.2:ℝ)/(p'.1:ℝ) := by
    intro heq
    obtain ⟨hqeq, haeq⟩ := eq_of_coprime_frac_eq hq1 hq1' hcop'' hcop''' heq
    exact hne (by ext <;> assumption)
  have hsub : ∀ q a : ℕ, outerAnnulus n q a ⊆ outerDisk n q a := by
    intro _q _a _t ht
    exact ht.2
  exact Disjoint.mono (hsub p.1 p.2) (hsub p'.1 p'.2)
    (outerDisk_disjoint n hn p.1 p'.1 p.2 p'.2 hq1 hq1' hQ1 hQ1' hfrac)

/-- **Outer assembly.** The restricted kernel over the outer target `remainder ∖ inner`
is the sum over admissible moduli `Q < q ≤ Q₁` of `c_q(j)` times the sinc factor. -/
lemma annInt_outerPhi (n : ℕ) (hn : 2^63 ≤ n) (j : ℤ) :
    annInt j (remainderRegion n \ innerRegion n)
      = ∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
          csum q j.natAbs
            * ((if j = 0 then
                  2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) - (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))
                else
                  (Real.sin (2 * Real.pi * j * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                      - Real.sin (2 * Real.pi * j * ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))))
                    / (Real.pi * j) : ℝ) : ℂ) := by
  calc annInt j (remainderRegion n \ innerRegion n)
      = ∑ p ∈ outerIndex n, annInt j (outerAnnulus n p.1 p.2) := by
        rw [remainder_inner_eq_outer_union n hn]
        exact annInt_biUnion_disjoint j _ _
          (fun p hp => measurableSet_outerAnnulus n p.1 p.2 hn
            (lt_of_le_of_lt (Nat.zero_le _) (mem_outerIndex_iff.mp hp).1))
          (fun p hp p' hp' hne => outerAnnulus_disjoint n hn p p' hp hp' hne)
    _ = ∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            annInt j (outerAnnulus n q a) := by
        have hpair : Set.PairwiseDisjoint
            ((Finset.Icc (Qf n + 1) (Q1f n) : Finset ℕ) : Set ℕ)
            (fun q : ℕ => ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q)).image
              (fun a => (q, a))) := by
          intro q _hq q' _hq' hne
          show Disjoint _ _
          rw [Finset.disjoint_iff_ne]
          intro x hx y hy hxy
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx hy
          obtain ⟨a, -, -, rfl⟩ := hx
          obtain ⟨b, -, -, rfl⟩ := hy
          exact hne (congrArg Prod.fst hxy)
        simp only [outerIndex]
        rw [Finset.sum_biUnion hpair]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_image]
        intro a _ha b _hb heq
        exact congrArg Prod.snd heq
    _ = ∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
          csum q j.natAbs
            * ((if j = 0 then
                  2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) - (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))
                else
                  (Real.sin (2 * Real.pi * j * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                      - Real.sin (2 * Real.pi * j * ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))))
                    / (Real.pi * j) : ℝ) : ℂ) := by
        have hpoint : ∀ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
            (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
                annInt j (outerAnnulus n q a))
              = csum q j.natAbs
                * ((if j = 0 then
                      2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)) - (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))
                    else
                      (Real.sin (2 * Real.pi * j * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                          - Real.sin (2 * Real.pi * j * ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))))
                        / (Real.pi * j) : ℝ) : ℂ) := by
          intro q hq
          have hlt : Qf n < q := by
            have := Finset.mem_Icc.mp hq
            omega
          exact annInt_outerAnnulus_sum n hn j q hlt
        exact Finset.sum_congr rfl hpoint

end OuterAnnulusInt

/-! ### Off-diagonal grouping: pair sums regrouped by target frequency -/

section OffDiagGroup

/-- Weighted Goldbach convolution over the square `0 ≤ k, l ≤ n`:
`G(m) = Σ_{k+l=m} w(k)w(l)`. -/
noncomputable def goldbachConv (n m : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n), GW i * GW (m - i)

lemma goldbachConv_of_two_lt (n m : ℕ) (hm : 2 * n < m) : goldbachConv n m = 0 := by
  unfold goldbachConv
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  omega

/-- For fixed `k₁`, the inner sum over `k₂` with the frequency condition `k₁+k₂ = m`
is a singleton fiber. -/
lemma sum_range_freq (n k1 m : ℕ) (f : ℕ → ℝ) :
    (∑ k2 ∈ Finset.range (n + 1), if k1 + k2 = m then f k2 else 0)
      = if k1 ≤ m ∧ m - k1 ≤ n then f (m - k1) else 0 := by
  classical
  by_cases hle : k1 ≤ m
  · have hkey : ∀ k2 : ℕ, (k1 + k2 = m) ↔ (k2 = m - k1) := by
      intro k2
      constructor <;> intro h <;> omega
    simp only [hkey, Finset.sum_ite_eq' (Finset.range (n + 1)) (m - k1) f]
    by_cases hm : m - k1 ≤ n
    · rw [if_pos (Finset.mem_range_succ_iff.mpr hm), if_pos ⟨hle, hm⟩]
    · rw [if_neg (Finset.mem_range_succ_iff.not.mpr hm), if_neg (by omega)]
  · have hzero : ∀ k2 ∈ Finset.range (n + 1), (if k1 + k2 = m then f k2 else 0) = 0 := by
      intro k2 hk
      simp only [Finset.mem_range] at hk
      rw [if_neg (by omega : k1 + k2 ≠ m)]
    rw [Finset.sum_congr rfl hzero, if_neg (by omega : ¬(k1 ≤ m ∧ m - k1 ≤ n))]
    simp

/-- The square-restricted anti-diagonal sum equals the one-dimensional convolution. -/
lemma sum_square_freq (n m : ℕ) :
    (∑ k1 ∈ Finset.range (n + 1), ∑ k2 ∈ Finset.range (n + 1),
        if k1 + k2 = m then GW k1 * GW k2 else 0)
      = goldbachConv n m := by
  classical
  rw [Finset.sum_congr rfl (fun k1 _ => sum_range_freq n k1 m (fun k2 => GW k1 * GW k2)),
    ← Finset.sum_filter]
  rfl

/-- The product-form fiber sum equals the one-dimensional convolution. -/
lemma sum_fiber_conv (n m : ℕ) :
    (∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
          (fun p => p.1 + p.2 = m), GW p.1 * GW p.2)
      = goldbachConv n m := by
  rw [Finset.sum_filter, Finset.product_eq_sprod,
    Finset.sum_product (Finset.range (n + 1)) (Finset.range (n + 1))
      (fun a => if a.1 + a.2 = m then GW a.1 * GW a.2 else 0)]
  exact sum_square_freq n m

/-- **Off-diagonal grouping.** The off-diagonal double sum of `floor_of_offdiag`
regroups by target frequency `m − n` into the weighted Goldbach convolution times
the restricted kernel `annInt`. -/
lemma offdiag_sum_grouped (n : ℕ) (B : Set ℝ) :
    (∑ k1 ∈ Finset.range (n + 1), ∑ k2 ∈ Finset.range (n + 1),
        (if k1 + k2 = n then 0 else GW k1 * GW k2) *
          (intervalIntegral (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
            (0:ℝ) 1 MeasureTheory.volume).re)
      = ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m ≠ n),
          goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re := by
  classical
  -- Step 1: rewrite each summand into the single-`if` form with `annInt`.
  have hstep1 : ∀ k1 ∈ Finset.range (n + 1), ∀ k2 ∈ Finset.range (n + 1),
      ((if k1 + k2 = n then 0 else GW k1 * GW k2) *
          (intervalIntegral (fun t => B.indicator (fun t => GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)) t)
            (0:ℝ) 1 MeasureTheory.volume).re)
        = (if k1 + k2 = n then 0
            else GW k1 * GW k2 * (annInt ((k1 + k2 : ℤ) - (n:ℤ)) B).re) := by
    intro k1 _ k2 _
    by_cases h : k1 + k2 = n
    · rw [if_pos h, if_pos h, zero_mul]
    · rw [if_neg h, if_neg h]
      congr 1
      unfold annInt
      push_cast
      rfl
  have hmaps : ∀ p ∈ (Finset.range (n + 1)).product (Finset.range (n + 1)),
      p.1 + p.2 ∈ Finset.range (2 * n + 1) := fun p hp => by
    have h1 := Finset.mem_product.mp hp
    rcases h1 with ⟨h1a, h1b⟩
    rw [Finset.mem_range] at h1a h1b ⊢
    omega
  rw [Finset.sum_congr rfl
    (fun k1 hk1 => Finset.sum_congr rfl (fun k2 hk2 => hstep1 k1 hk1 k2 hk2))]
  rw [← Finset.sum_product' (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun k1 k2 => if k1 + k2 = n then 0
      else GW k1 * GW k2 * (annInt ((k1:ℤ) + (k2:ℤ) - (n:ℤ)) B).re), Finset.sum_filter]
  refine (Finset.sum_fiberwise_of_maps_to hmaps (fun p => if p.1 + p.2 = n then 0
    else GW p.1 * GW p.2 * (annInt ((p.1 + p.2 : ℤ) - (n:ℤ)) B).re)).symm.trans ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmn : m = n
  · rw [if_neg (by omega : ¬(m ≠ n))]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [if_pos (by omega : p.1 + p.2 = n)]
  · rw [if_pos hmn]
    rw [Finset.sum_congr rfl (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hfr : ((p.1:ℤ) + (p.2:ℤ)) = (m:ℤ) := by exact_mod_cast hp.2
      rw [if_neg (by omega : p.1 + p.2 ≠ n), hfr]), ← sum_fiber_conv, ← Finset.sum_mul]

end OffDiagGroup

end OuterPhi


/-! ### Elementary Möbius input for the small-`j` regime

The small-`j` class-uniformity estimate reduces to the elementary bound
`|∑_{k≤y} μ(k)/k| ≤ 2` for `y ≥ 1`, applied at `y = ⌊Q₁/d⌋` and `y = ⌊Q/d⌋`
after expanding `∑_{Q<q≤Q₁} c_q(j)/q` into a divisor sum.  The three standard
identities below are formalized from scratch; they are elementary consequences
of Möbius inversion over divisors and need no deep analytic input. -/

section MertensInput

/-- **Möbius inversion over divisors** (real-valued): `∑_{d|n} μ(d) = [n = 1]`. -/
lemma sum_moebius_divisors_eq (n : ℕ) :
    ∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)
  have h1 := congrArg (fun F : ArithmeticFunction ℝ => F n) h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
  exact h1

/-- **Elementary Möbius summatory identity**: `∑_{k≤y} μ(k)·⌊y/k⌋ = 1` for `y ≥ 1`. -/
lemma sum_moebius_mul_floor_eq_one (y : ℕ) (hy : 0 < y) :
    ∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * ((y / k : ℕ) : ℝ) = 1 := by
  have hswap : ∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * ((y / k : ℕ) : ℝ)
      = ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ Nat.divisors m, (ArithmeticFunction.moebius d : ℝ) := by
    have hcard : ∀ k ∈ Finset.Icc 1 y,
        (ArithmeticFunction.moebius k : ℝ) * ((y / k : ℕ) : ℝ)
          = ∑ e ∈ Finset.Icc 1 y, if k ∣ e then (ArithmeticFunction.moebius k : ℝ) else 0 := by
      intro k hk
      have hw : (Finset.Icc 1 y).filter (fun e => k ∣ e)
          = (Finset.Ioc 0 y).filter (fun e => k ∣ e) := by
        refine Finset.ext fun e => ?_
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · intro h
          have hkd : k ∣ e := h.2
          rcases hkd with ⟨c, hc⟩
          exact And.intro (And.intro (by omega) (by omega)) (Exists.intro c hc)
        · intro h
          have hkd : k ∣ e := h.2
          rcases hkd with ⟨c, hc⟩
          exact And.intro (And.intro (by omega) (by omega)) (Exists.intro c hc)
      rw [← Finset.sum_filter, hw, ← Nat.Ioc_filter_dvd_card_eq_div, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun k hk => hcard k hk), Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdiv : (Finset.Icc 1 y).filter (fun k => k ∣ e) = Nat.divisors e := by
      refine Finset.ext fun k => ?_
      have hemem : 1 ≤ e ∧ e ≤ y := Finset.mem_Icc.mp he
      have h1e : 1 ≤ e := hemem.1
      have h2e : e ≤ y := hemem.2
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · intro h
        exact And.intro h.2 (by omega)
      · intro h
        have hk1 : 1 ≤ k := by
          have hpos : 0 < k := Nat.pos_of_dvd_of_pos h.1 (by omega)
          omega
        have hky : k ≤ y := Nat.le_trans (Nat.le_of_dvd (by omega) h.1) (by omega)
        exact And.intro (And.intro hk1 hky) h.1
    rw [← Finset.sum_filter, hdiv, sum_moebius_divisors_eq]
  rw [hswap]
  have hfin : ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ Nat.divisors m, (ArithmeticFunction.moebius d : ℝ)
      = ∑ m ∈ Finset.Icc 1 y, (if m = 1 then 1 else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_moebius_divisors_eq]
  rw [hfin, Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

/-- **Elementary Möbius summatory bound**: `|∑_{k≤y} μ(k)/k| ≤ 2` for `y ≥ 1`.
This is the only input the small-`j` regime needs; it is unconditional and
elementary (the tail `∑ μ(k)·((y%k)/k)` is bounded termwise by `y`). -/
lemma abs_sum_moebius_div_le_two (y : ℕ) (hy : 0 < y) :
    |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) / k| ≤ 2 := by
  have hyR : (0:ℝ) < y := by exact_mod_cast hy
  have hexpand : ∀ k : ℕ, ((ArithmeticFunction.moebius k : ℝ) / (k:ℝ)) * (y:ℝ)
      = (ArithmeticFunction.moebius k : ℝ) * ((y / k : ℕ) : ℝ)
        + (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ)) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hdm : ((y / k : ℕ) : ℝ) * (k:ℝ) + ((y % k : ℕ) : ℝ) = (y:ℝ) := by
        exact_mod_cast Nat.div_add_mod' y k
      have hkne : (k:ℝ) ≠ 0 := by positivity
      calc ((ArithmeticFunction.moebius k : ℝ) / (k:ℝ)) * (y:ℝ)
          = (ArithmeticFunction.moebius k : ℝ) * ((y:ℝ) / (k:ℝ)) := by ring
        _ = (ArithmeticFunction.moebius k : ℝ)
              * (((y / k : ℕ) : ℝ) + (((y % k : ℕ) : ℝ) / (k:ℝ))) := by
            congr 1
            rw [div_eq_iff hkne]
            field_simp
            linarith [hdm]
        _ = (ArithmeticFunction.moebius k : ℝ) * ((y / k : ℕ) : ℝ)
              + (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ)) := by
            ring
  have key : (∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) / k) * (y:ℝ)
      = (∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * ((y / k : ℕ) : ℝ))
        + ∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hexpand k
  have hfrac : |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))|
      ≤ (y:ℝ) := by
    have h1 : |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 y, |(ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k ∈ Finset.Icc 1 y, |(ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))|
        ≤ (y:ℝ) := by
      have hcard : (∑ k ∈ Finset.Icc 1 y, (1:ℝ)) = (y:ℝ) := by
        simp [Finset.sum_const, Nat.card_Icc]
      have hstep : ∑ k ∈ Finset.Icc 1 y, |(ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))|
          ≤ ∑ k ∈ Finset.Icc 1 y, (1:ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkpos : (0:ℝ) < k := by
          rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩; exact_mod_cast h1
        have hmod : (y % k : ℕ) < k := Nat.mod_lt y (by exact_mod_cast hkpos)
        have hnonneg : 0 ≤ ((y % k : ℕ) : ℝ) / (k:ℝ) := by positivity
        have hle : ((y % k : ℕ) : ℝ) / (k:ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hmod.le
        have hμ : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
        have hbabs : |((y % k : ℕ) : ℝ) / (k:ℝ)| = ((y % k : ℕ) : ℝ) / (k:ℝ) :=
          abs_of_nonneg hnonneg
        have h1k : |(ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))|
            ≤ |(ArithmeticFunction.moebius k : ℝ)| * |((y % k : ℕ) : ℝ) / (k:ℝ)| := (abs_mul _ _).le
        rw [hbabs] at h1k
        have h2k : |(ArithmeticFunction.moebius k : ℝ)| * (((y % k : ℕ) : ℝ) / (k:ℝ))
            ≤ 1 * (((y % k : ℕ) : ℝ) / (k:ℝ)) :=
          mul_le_mul_of_nonneg_right hμ hnonneg
        have h3k : 1 * (((y % k : ℕ) : ℝ) / (k:ℝ)) = (((y % k : ℕ) : ℝ) / (k:ℝ)) := by ring
        linarith [h1k, h2k, h3k, hle]
      linarith [hstep, hcard]
    linarith [h1, h2]
  have hmain : |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) / k| * (y:ℝ)
      ≤ 1 + (y:ℝ) := by
    have h1 : |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) / k| * (y:ℝ)
        = |(∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) / k) * (y:ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ y)]
    rw [h1, key, sum_moebius_mul_floor_eq_one y hy]
    have h2 : |(1:ℝ) + ∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))|
        ≤ (1:ℝ) + |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) * (((y % k : ℕ) : ℝ) / (k:ℝ))| := by
      simpa using abs_add_le (1:ℝ) _
    linarith [h2, hfrac]
  have hyne : (y:ℝ) ≠ 0 := ne_of_gt hyR
  have hfinal : |∑ k ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius k : ℝ) / k| ≤ 1 + 1/(y:ℝ) := by
    have hformsame : (1:ℝ) + 1 / (y:ℝ) = (1 + (y:ℝ)) / (y:ℝ) := by
      field_simp
      ring
    rw [hformsame, le_div_iff₀ hyR]
    exact hmain
  have h2 : (1:ℝ) + 1/(y:ℝ) ≤ 2 := by
    have h4 : (1:ℝ) / y ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hy
    linarith
  linarith

end MertensInput


section AnnulusParseval

/-! ### Parseval grouping on a measurable set

The Goldbach integrand `fG n t = (Σ_{k≤n} w_k e(kt))² e(-nt)` expands pointwise
into the frequency-grouped sum over targets `m` of the convolution weight
`goldbachConv n m` against `e((m-n)t)`. Integrating over any measurable set and
taking real parts regroups the frozen `J` functional into the `annInt` form. -/

/-- **Pointwise convolution expansion.** The Goldbach integrand is the sum over
target frequencies `m` of the convolution weight `goldbachConv n m` against the
character `e((m-n)t)`. -/
lemma fG_eq_sum (n : ℕ) (t : ℝ) : fG n t
    = ∑ m ∈ (Finset.range (2 * n + 1)), (goldbachConv n m : ℂ) * GE (((m:ℝ) - (n:ℝ)) * t) := by
  classical
  rw [fG, pointwise_expand]
  have hfiber : ∀ m ∈ Finset.range (2 * n + 1),
      (goldbachConv n m : ℂ) * GE (((m:ℝ) - (n:ℝ)) * t)
        = ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
            (fun p => p.1 + p.2 = m),
          ((GW p.1 * GW p.2 : ℝ) : ℂ) * GE (((p.1:ℝ) + (p.2:ℝ) - (n:ℝ)) * t) := by
    intro m _
    rw [← sum_fiber_conv n m]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hpm : ((p.1:ℝ) + (p.2:ℝ)) = (m:ℝ) := by exact_mod_cast hp.2
    rw [hpm]
  have hmaps : ∀ p ∈ (Finset.range (n + 1)).product (Finset.range (n + 1)),
      p.1 + p.2 ∈ Finset.range (2 * n + 1) := fun p hp => by
    have h1 := Finset.mem_product.mp hp
    rcases h1 with ⟨h1a, h1b⟩
    rw [Finset.mem_range] at h1a h1b ⊢
    omega
  have hswap : ∑ m ∈ (Finset.range (2 * n + 1)),
        ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
            (fun p => p.1 + p.2 = m),
          ((GW p.1 * GW p.2 : ℝ) : ℂ) * GE (((p.1:ℝ) + (p.2:ℝ) - (n:ℝ)) * t)
      = ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))),
          ((GW p.1 * GW p.2 : ℝ) : ℂ) * GE (((p.1:ℝ) + (p.2:ℝ) - (n:ℝ)) * t) :=
    Finset.sum_fiberwise_of_maps_to hmaps (fun p => ((GW p.1 * GW p.2 : ℝ) : ℂ)
      * GE (((p.1:ℝ) + (p.2:ℝ) - (n:ℝ)) * t))
  have hflat : ∑ k1 ∈ Finset.range (n + 1), ∑ k2 ∈ Finset.range (n + 1),
      ((GW k1 * GW k2 : ℝ) : ℂ) * GE (((k1:ℝ) + (k2:ℝ) - (n:ℝ)) * t)
      = ∑ p ∈ (Finset.range (n + 1)).product (Finset.range (n + 1)),
          ((GW p.1 * GW p.2 : ℝ) : ℂ) * GE (((p.1:ℝ) + (p.2:ℝ) - (n:ℝ)) * t) :=
    (Finset.sum_product (Finset.range (n + 1)) (Finset.range (n + 1))
      (fun p => ((GW p.1 * GW p.2 : ℝ) : ℂ) * GE (((p.1:ℝ) + (p.2:ℝ) - (n:ℝ)) * t))).symm
  rw [Finset.sum_congr rfl (fun m hm => hfiber m hm), hswap]
  exact hflat

/-- **Parseval grouping.** For any measurable set `B`, the Goldbach `J` functional
over `B` is the frequency-grouped sum of the convolution weights against the
restricted characters. -/
lemma JG_eq_grouped (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    JG n B
      = ∑ m ∈ (Finset.range (2 * n + 1)),
          goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re := by
  classical
  have hint : ∀ t : ℝ, B.indicator (fG n) t
      = ∑ m ∈ (Finset.range (2 * n + 1)),
          (goldbachConv n m : ℂ) * B.indicator (fun t' => GE (((m:ℝ) - (n:ℝ)) * t')) t := by
    intro t
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht, fG_eq_sum]
      simp [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      simp [Set.indicator_of_notMem ht]
  have hint2 : IntervalIntegrable (fun t => B.indicator (fG n) t) MeasureTheory.volume
      (0:ℝ) 1 :=
    intervalIntegrable_indicator_continuous (continuous_fG n) hB
  have hsum : ∀ m ∈ Finset.range (2 * n + 1),
      IntervalIntegrable (fun t => (goldbachConv n m : ℂ)
          * B.indicator (fun t' => GE (((m:ℝ) - (n:ℝ)) * t')) t)
        MeasureTheory.volume (0:ℝ) 1 := by
    intro m _
    exact IntervalIntegrable.const_mul
      (intervalIntegrable_indicator_continuous
        (continuous_GE.comp (continuous_const.mul continuous_id)) hB) _
  calc JG n B
      = (intervalIntegral (fun t => B.indicator (fG n) t) (0:ℝ) 1 MeasureTheory.volume).re :=
        rfl
    _ = (intervalIntegral (fun t => ∑ m ∈ (Finset.range (2 * n + 1)),
            (goldbachConv n m : ℂ) * B.indicator (fun t' => GE (((m:ℝ) - (n:ℝ)) * t')) t)
          (0:ℝ) 1 MeasureTheory.volume).re := by
        congr 1
        exact intervalIntegral.integral_congr (fun t _ => hint t)
    _ = (∑ m ∈ (Finset.range (2 * n + 1)), intervalIntegral (fun t =>
            (goldbachConv n m : ℂ) * B.indicator (fun t' => GE (((m:ℝ) - (n:ℝ)) * t')) t)
          (0:ℝ) 1 MeasureTheory.volume).re := by
        congr 1
        exact intervalIntegral.integral_finsetSum (fun m hm => hsum m hm)
    _ = ∑ m ∈ (Finset.range (2 * n + 1)), (intervalIntegral (fun t =>
            (goldbachConv n m : ℂ) * B.indicator (fun t' => GE (((m:ℝ) - (n:ℝ)) * t')) t)
          (0:ℝ) 1 MeasureTheory.volume).re := by
        simp only [Complex.re_sum]
    _ = ∑ m ∈ (Finset.range (2 * n + 1)),
          goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have hcast : (((m:ℤ) - (n:ℤ) : ℤ) : ℝ) = (m:ℝ) - (n:ℝ) := by push_cast; ring
        unfold annInt
        rw [hcast, intervalIntegral.integral_const_mul]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

end AnnulusParseval


section EvenProjection

/-! ### Even-frequency projection

For even `n`, the even-`m` part of the grouped signed sum is extracted exactly by
the frequency projector `(1 + (-1)^(m-n)) / 2`: it equals half of the plain plus the
half-shifted `J` values, minus the `m = n` diagonal. The twisted term is the `J`
functional over the half-period translate of the set, because `GE` at a half-integer
is the parity sign. -/

/-- `GE` at a half-integer is the parity sign of `j`. -/
lemma GE_half_int (j : ℤ) : GE ((j:ℝ) / 2) = if j % 2 = 0 then 1 else -1 := by
  have hsplit : (j:ℝ)/2 = (j:ℝ)*(1/2) := by ring
  rw [hsplit, GE_int_mul j (1/2)]
  rcases Int.emod_two_eq_zero_or_one j with h | h
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    have hc : (2 * Real.pi * Complex.I) * (j:ℂ) * (1/2:ℝ)
        = (k:ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hk]; push_cast; ring
    rw [hc, Complex.exp_int_mul_two_pi_mul_I]
  · rw [if_neg (fun h0 => by rw [h0] at h; linarith)]
    have hd : 2 ∣ j - 1 := ⟨j / 2, by have := Int.emod_add_mul_ediv j 2; rw [h] at this; linarith⟩
    obtain ⟨k, hk⟩ := hd
    have hj : j = 2 * k + 1 := by linarith
    have hc : (2 * Real.pi * Complex.I) * (j:ℂ) * (1/2:ℝ)
        = (k:ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      rw [hj]; push_cast; ring
    rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    norm_num

/-- The half-period translate of `B`, folded back into the unit interval:
`u ∈ shiftHalf B ↔ u + 1/2 ∈ B ∨ u - 1/2 ∈ B`. -/
noncomputable def shiftHalf (B : Set ℝ) : Set ℝ :=
  (fun t : ℝ => t + 1 / 2) ⁻¹' B ∪ (fun t : ℝ => t - 1 / 2) ⁻¹' B

lemma mem_shiftHalf {B : Set ℝ} {u : ℝ} :
    u ∈ shiftHalf B ↔ u + 1 / 2 ∈ B ∨ u - 1 / 2 ∈ B := by
  unfold shiftHalf
  simp only [Set.mem_union, Set.mem_preimage]

lemma measurableSet_shiftHalf {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (shiftHalf B) := by
  unfold shiftHalf
  exact (hB.preimage (measurable_id.add measurable_const)).union
    (hB.preimage (measurable_id.sub measurable_const))

/-- The annulus integral over the half-period translate carries the parity sign:
`+` for even frequency, `-` for odd. -/
lemma annInt_shiftHalf (j : ℤ) (B : Set ℝ) (hB : MeasurableSet B) (hBsub : B ⊆ Set.Icc (0:ℝ) 1) :
    annInt j (shiftHalf B) = (if j % 2 = 0 then (1:ℂ) else -1) * annInt j B := by
  classical
  have hint : IntervalIntegrable (B.indicator (fun t => GE ((j:ℝ) * t)))
      MeasureTheory.volume (0:ℝ) 1 :=
    intervalIntegrable_indicator_continuous (continuous_GE_int_mul j) hB
  have hintL : IntervalIntegrable (B.indicator (fun t => GE ((j:ℝ) * t)))
      MeasureTheory.volume (0:ℝ) (1/2:ℝ) :=
    hint.mono (Set.uIcc_subset_uIcc (by simp only [Set.mem_uIcc]; norm_num)
      (by simp only [Set.mem_uIcc]; norm_num)) le_rfl
  have hintR : IntervalIntegrable (B.indicator (fun t => GE ((j:ℝ) * t)))
      MeasureTheory.volume (1/2:ℝ) 1 :=
    hint.mono (Set.uIcc_subset_uIcc (by simp only [Set.mem_uIcc]; norm_num)
      (by simp only [Set.mem_uIcc]; norm_num)) le_rfl
  have hintNL : IntervalIntegrable ((shiftHalf B).indicator (fun t => GE ((j:ℝ) * t)))
      MeasureTheory.volume (0:ℝ) (1/2:ℝ) :=
    (intervalIntegrable_indicator_continuous (continuous_GE_int_mul j)
      (measurableSet_shiftHalf hB)).mono
      (Set.uIcc_subset_uIcc (by simp only [Set.mem_uIcc]; norm_num)
      (by simp only [Set.mem_uIcc]; norm_num)) le_rfl
  have hintNR : IntervalIntegrable ((shiftHalf B).indicator (fun t => GE ((j:ℝ) * t)))
      MeasureTheory.volume (1/2:ℝ) 1 :=
    (intervalIntegrable_indicator_continuous (continuous_GE_int_mul j)
      (measurableSet_shiftHalf hB)).mono
      (Set.uIcc_subset_uIcc (by simp only [Set.mem_uIcc]; norm_num)
      (by simp only [Set.mem_uIcc]; norm_num)) le_rfl
  have hae0 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0:ℝ) := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ (t ≠ 0)} = {0} := by
      ext t; simp only [Set.mem_setOf, not_not]; tauto
    rw [hset]
    simpa using Real.volume_singleton (0:ℝ)
  have haeH : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1/2:ℝ) := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ (t ≠ 1/2)} = {1/2} := by
      ext t; simp only [Set.mem_setOf, not_not]; tauto
    rw [hset]
    simpa using Real.volume_singleton (1/2:ℝ)
  have hL : ∫ t in (0:ℝ)..(1/2), (shiftHalf B).indicator (fun t' => GE ((j:ℝ) * t')) t
      = ∫ t in (0:ℝ)..(1/2), B.indicator (fun u => GE ((j:ℝ) * (u - 1/2))) (t + 1/2) := by
    rw [intervalIntegral.integral_congr_ae]
    exact haeH.mono (fun t htne hmem => by
      rcases lt_or_gt_of_ne htne with ht | ht
      · have hnotin : t - 1/2 ∉ B := by
          intro hb
          have hle := hBsub hb
          simp only [Set.mem_Icc] at hle
          linarith
        have hreq : ((t + 1/2 ∈ B ∨ t - 1/2 ∈ B) ↔ t + 1/2 ∈ B) :=
          ⟨fun h => h.resolve_right hnotin, fun h => Or.inl h⟩
        simp only [mem_shiftHalf, Set.indicator_apply, hreq]
        by_cases hb : t + 1/2 ∈ B
        · rw [if_pos hb, if_pos hb, show (t + 1/2) - 1/2 = t by ring]
        · rw [if_neg hb, if_neg hb]
      · exfalso
        rcases Set.mem_uIoc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)
  have hR : ∫ t in (1/2:ℝ)..1, (shiftHalf B).indicator (fun t' => GE ((j:ℝ) * t')) t
      = ∫ t in (1/2:ℝ)..1, B.indicator (fun u => GE ((j:ℝ) * (u + 1/2))) (t - 1/2) := by
    rw [intervalIntegral.integral_congr_ae]
    exact haeH.mono (fun t htne hmem => by
      rcases lt_or_gt_of_ne htne with ht | ht
      · exfalso
        rcases Set.mem_uIoc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · have hnotin : t + 1/2 ∉ B := by
          intro hb
          have hle := hBsub hb
          simp only [Set.mem_Icc] at hle
          linarith
        have hreq : ((t + 1/2 ∈ B ∨ t - 1/2 ∈ B) ↔ t - 1/2 ∈ B) :=
          ⟨fun h => h.resolve_left hnotin, fun h => Or.inr h⟩
        simp only [mem_shiftHalf, Set.indicator_apply, hreq]
        by_cases hb : t - 1/2 ∈ B
        · rw [if_pos hb, if_pos hb, show (t - 1/2) + 1/2 = t by ring]
        · rw [if_neg hb, if_neg hb])
  have hsignL : ∫ u in (1/2:ℝ)..1, B.indicator (fun v => GE ((j:ℝ) * (v - 1/2))) u
      = GE (-(j:ℝ)/2) * ∫ u in (1/2:ℝ)..1, B.indicator (fun t => GE ((j:ℝ) * t)) u := by
    rw [← intervalIntegral.integral_const_mul (GE (-(j:ℝ)/2))]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    by_cases hb : u ∈ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      have hsplit : (j:ℝ)*(u - 1/2) = (j:ℝ)*u + (-(j:ℝ)/2) := by ring
      rw [hsplit, GE_add]; ring
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]; ring
  have hsignR : ∫ u in (0:ℝ)..(1/2), B.indicator (fun v => GE ((j:ℝ) * (v + 1/2))) u
      = GE ((j:ℝ)/2) * ∫ u in (0:ℝ)..(1/2), B.indicator (fun t => GE ((j:ℝ) * t)) u := by
    rw [← intervalIntegral.integral_const_mul (GE ((j:ℝ)/2))]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    by_cases hb : u ∈ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      have hsplit : (j:ℝ)*(u + 1/2) = (j:ℝ)*u + ((j:ℝ)/2) := by ring
      rw [hsplit, GE_add]; ring
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]; ring
  have hzeroR : ∫ u in (1:ℝ)..(3/2), B.indicator (fun t => GE ((j:ℝ) * t)) u = 0 := by
    rw [intervalIntegral.integral_congr_ae' (f := B.indicator (fun t => GE ((j:ℝ) * t)))
      (g := fun _ => (0:ℂ)) (a := 1) (b := 3/2)
      (h := Filter.Eventually.of_forall (fun u hu => by
        have h1 : (1:ℝ) < u := hu.1
        have hnotin : u ∉ B := by
          intro hb
          have hle := hBsub hb
          simp only [Set.mem_Icc] at hle
          linarith
        simp [hnotin]))
      (h' := Filter.Eventually.of_forall (fun x hx => by
        have h1 : (3/2:ℝ) < x := hx.1
        have h2 : x ≤ (1:ℝ) := hx.2
        linarith))]
    simp
  have hzeroL : ∫ u in (-1/2:ℝ)..(0:ℝ), B.indicator (fun t => GE ((j:ℝ) * t)) u = 0 := by
    rw [intervalIntegral.integral_congr_ae (f := B.indicator (fun t => GE ((j:ℝ) * t)))
      (g := fun _ => (0:ℂ)) (a := -1/2) (b := 0)
      (h := hae0.mono (fun u hune hmem => by
        rcases Set.mem_uIoc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : u < 0 := lt_of_le_of_ne h2 hune
          have hnotin : u ∉ B := by
            intro hb
            have hle := hBsub hb
            simp only [Set.mem_Icc] at hle
            linarith
          simp [hnotin]
        · linarith))]
    simp
  have hGE : GE (-(j:ℝ)/2) = GE ((j:ℝ)/2) := by
    have h0 : GE ((0:ℝ)) = 1 := by simp [GE]
    have hprod : GE (-(j:ℝ)/2) * GE ((j:ℝ)/2) = 1 := by
      have h1 := GE_add (-(j:ℝ)/2) ((j:ℝ)/2)
      have h2 : -(j:ℝ)/2 + (j:ℝ)/2 = 0 := by ring
      rw [h1, h2]
      exact h0
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · have hr : GE ((j:ℝ)/2) = 1 := by rw [GE_half_int j, if_pos h]
      rw [hr, mul_one] at hprod
      rw [hprod, hr]
    · have hr : GE ((j:ℝ)/2) = -(1:ℂ) := by
        rw [GE_half_int j, if_neg (fun h0 => by rw [h0] at h; linarith)]
      rw [hr, mul_neg_one] at hprod
      rw [hr]
      exact neg_eq_iff_eq_neg.mp hprod
  calc annInt j (shiftHalf B)
      = ∫ t in (0:ℝ)..1, (shiftHalf B).indicator (fun t' => GE ((j:ℝ) * t')) t := rfl
    _ = (∫ t in (0:ℝ)..(1/2), (shiftHalf B).indicator (fun t' => GE ((j:ℝ) * t')) t)
        + (∫ t in (1/2:ℝ)..1, (shiftHalf B).indicator (fun t' => GE ((j:ℝ) * t')) t) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hintNL hintNR]
    _ = (∫ t in (0:ℝ)..(1/2), B.indicator (fun u => GE ((j:ℝ) * (u - 1/2))) (t + 1/2))
        + (∫ t in (1/2:ℝ)..1, B.indicator (fun u => GE ((j:ℝ) * (u + 1/2))) (t - 1/2)) := by
        rw [hL, hR]
    _ = (∫ u in (1/2:ℝ)..1, B.indicator (fun v => GE ((j:ℝ) * (v - 1/2))) u)
        + (∫ u in (0:ℝ)..(1/2), B.indicator (fun v => GE ((j:ℝ) * (v + 1/2))) u) := by
        rw [intervalIntegral.integral_comp_add_right,
          intervalIntegral.integral_comp_sub_right]
        norm_num
    _ = GE (-(j:ℝ)/2) * (∫ u in (1/2:ℝ)..1, B.indicator (fun t => GE ((j:ℝ) * t)) u)
        + GE ((j:ℝ)/2) * (∫ u in (0:ℝ)..(1/2), B.indicator (fun t => GE ((j:ℝ) * t)) u) := by
        rw [hsignL, hsignR]
    _ = GE ((j:ℝ)/2) * ((∫ u in (0:ℝ)..(1/2), B.indicator (fun t => GE ((j:ℝ) * t)) u)
        + (∫ u in (1/2:ℝ)..1, B.indicator (fun t => GE ((j:ℝ) * t)) u)) := by
        rw [hGE]; ring
    _ = GE ((j:ℝ)/2) * (∫ t in (0:ℝ)..1, B.indicator (fun t' => GE ((j:ℝ) * t')) t) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
    _ = (if j % 2 = 0 then (1:ℂ) else -1) * annInt j B := by
        rw [GE_half_int]; rfl

/-- **Even-frequency projection.** For even `n`, the even-`m`, off-diagonal part of the
grouped Goldbach sum is exactly half of `JG` at `B` plus `JG` at the half-period
translate `shiftHalf B`, minus the `m = n` diagonal term. -/
lemma JG_even_projection (n : ℕ) (hn : Even n) (B : Set ℝ) (hB : MeasurableSet B)
    (hBsub : B ⊆ Set.Icc (0:ℝ) 1) :
    ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re
      = (JG n B + JG n (shiftHalf B)) / 2 - goldbachConv n n * (annInt 0 B).re := by
  obtain ⟨k, hk⟩ := hn
  have hn_even : n % 2 = 0 := by rw [hk]; omega
  have hpar : ∀ m : ℕ, (((m:ℤ) - (n:ℤ)) % 2 = 0 ↔ m % 2 = 0) := by
    intro m
    have hnz : (n:ℤ) = 2 * (k:ℤ) := by rw [hk]; push_cast; ring
    have h1 : ((m:ℤ) - (n:ℤ)) % 2 = (m:ℤ) % 2 := by rw [hnz]; omega
    have h2 : (m:ℤ) % 2 = ((m % 2 : ℕ) : ℤ) := (Int.natCast_mod m 2).symm
    rw [h1, h2, Nat.cast_eq_zero]
  have hshift : ∀ m : ℕ, (annInt ((m:ℤ) - (n:ℤ)) (shiftHalf B)).re
      = (if m % 2 = 0 then (1:ℝ) else -1) * (annInt ((m:ℤ) - (n:ℤ)) B).re := by
    intro m
    by_cases hm2 : m % 2 = 0
    · rw [annInt_shiftHalf ((m:ℤ) - (n:ℤ)) B hB hBsub, if_pos ((hpar m).mpr hm2),
        if_pos hm2, one_mul, one_mul]
    · rw [annInt_shiftHalf ((m:ℤ) - (n:ℤ)) B hB hBsub, if_neg (fun h => hm2 ((hpar m).mp h)),
        if_neg hm2, neg_one_mul, Complex.neg_re, neg_one_mul]
  have hmain : JG n B + JG n (shiftHalf B)
      = 2 * ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0),
          goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re := by
    rw [JG_eq_grouped n B hB, JG_eq_grouped n (shiftHalf B) (measurableSet_shiftHalf hB),
      ← Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hshift m]
    by_cases hm2 : m % 2 = 0
    · rw [if_pos hm2, if_pos hm2]; ring
    · rw [if_neg hm2, if_neg hm2]; ring
  have hhalf : ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re
      = (JG n B + JG n (shiftHalf B)) / 2 := by
    rw [hmain]; ring
  have hinsert : (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0)
      = insert n ((Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hmn : m = n
    · rw [hmn]
      simp only [Finset.mem_insert, eq_self_iff_true, true_or, iff_true,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hn_even⟩
    · simp only [Finset.mem_insert, ne_eq, hmn, false_or, Finset.mem_filter,
        not_false_iff, and_true]
  have hfin : ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re
      = goldbachConv n n * (annInt ((n:ℤ) - (n:ℤ)) B).re
        + ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
          goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re := by
    rw [hinsert, Finset.sum_insert (by simp)]
  calc ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) B).re
    _ = (JG n B + JG n (shiftHalf B)) / 2 - goldbachConv n n * (annInt ((n:ℤ) - (n:ℤ)) B).re := by
        linarith
    _ = (JG n B + JG n (shiftHalf B)) / 2 - goldbachConv n n * (annInt 0 B).re := by
        rw [sub_self]


section KernelCollapse

open scoped ComplexConjugate

/-! ### Kernel-mass collapse calculus

The model term of the medium-band signed estimate is the square of the geometric
(Dirichlet-type) kernel against the twist `e(-n t)`. On each annulus arm the
pointwise Parseval identity collapses it to the (real, nonnegative) kernel mass,
and summing over the reduced residues factors the Ramanujan sum out. -/

/-- The squared kernel norm is interval-integrable on any interval. -/
lemma intervalIntegrable_kernel_norm (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2)
      MeasureTheory.volume a b :=
  ((continuous_kernel n).norm.pow 2).intervalIntegrable a b

/-- Reflected geometric-sum reindexing `k ↦ n - k`. -/
lemma kernel_sum_reflect (n : ℕ) (u : ℝ) :
    ∑ k ∈ Finset.range (n + 1), GoldbachExplicitModeledMajor.phase (((k:ℝ) - (n:ℝ)) * u)
      = ∑ k ∈ Finset.range (n + 1), GoldbachExplicitModeledMajor.phase ((-((k:ℕ):ℝ)) * u) := by
  symm
  refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    simp only [] at hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    omega
  · intro b hb
    have hb' := Finset.mem_range.mp hb
    refine ⟨n - b, Finset.mem_range.mpr (by omega), ?_⟩
    have hbb : n - (n - b) = b := by omega
    exact hbb
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    have hcast : ((n - a : ℕ) : ℝ) = (n:ℝ) - (a:ℝ) := Nat.cast_sub (by omega)
    congr 1
    rw [hcast]
    ring

/-- The kernel times the terminal phase is the conjugate kernel. -/
lemma kernel_mul_phase_neg (n : ℕ) (u : ℝ) :
    GoldbachExplicitModeledMajor.kernel n u * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * u)
      = conj (GoldbachExplicitModeledMajor.kernel n u) := by
  have hstep : ∀ k ∈ Finset.range (n+1), GoldbachExplicitModeledMajor.phase ((k:ℝ)*u)
      * GoldbachExplicitModeledMajor.phase (-(n:ℝ)*u)
      = GoldbachExplicitModeledMajor.phase (((k:ℝ) - (n:ℝ))*u) := by
    intro k _
    rw [phase_add]
    congr 1
    ring
  unfold GoldbachExplicitModeledMajor.kernel
  rw [Finset.sum_mul, Finset.sum_congr rfl (fun k hk => hstep k hk), kernel_sum_reflect,
    map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [conj_phase, neg_mul]

/-- **Pointwise Parseval.** `K_n(u)² · e(-n u) = |K_n(u)|²`. -/
lemma kernel_sq_mul_phase_neg (n : ℕ) (u : ℝ) :
    GoldbachExplicitModeledMajor.kernel n u ^ 2 * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * u)
      = (‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2 : ℂ) := by
  calc GoldbachExplicitModeledMajor.kernel n u ^ 2 * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * u)
      = GoldbachExplicitModeledMajor.kernel n u
          * (GoldbachExplicitModeledMajor.kernel n u
            * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * u)) := by ring
    _ = GoldbachExplicitModeledMajor.kernel n u
          * conj (GoldbachExplicitModeledMajor.kernel n u) := by
        rw [kernel_mul_phase_neg]
    _ = (‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2 : ℂ) :=
        Complex.mul_conj' (GoldbachExplicitModeledMajor.kernel n u)

/-- The kernel-mass difference over a symmetric pair of intervals. -/
lemma kernelMass_sub_intervals (n : ℕ) (h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) :
    GoldbachExplicitModeledMajor.kernelMass n H - GoldbachExplicitModeledMajor.kernelMass n h
      = (∫ t in (-H)..(-h), ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2)
        + (∫ t in h..H, ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2) := by
  have hint := intervalIntegrable_kernel_norm n
  unfold GoldbachExplicitModeledMajor.kernelMass
  have hsplit1 : ∫ t in (-H)..H, ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2
      = (∫ t in (-H)..(-h), ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2)
        + (∫ t in (-h)..H, ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint (-H) (-h)) (hint (-h) H)).symm
  have hsplit2 : ∫ t in (-h)..H, ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2
      = (∫ t in (-h)..h, ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2)
        + (∫ t in h..H, ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint (-h) h) (hint h H)).symm
  rw [hsplit1, hsplit2]
  ring

/-- The kernel norm is even. -/
lemma kernel_norm_even (n : ℕ) (t : ℝ) :
    ‖GoldbachExplicitModeledMajor.kernel n (-t)‖ ^ 2
      = ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2 := by
  have hconj : GoldbachExplicitModeledMajor.kernel n (-t)
      = conj (GoldbachExplicitModeledMajor.kernel n t) := by
    unfold GoldbachExplicitModeledMajor.kernel
    rw [map_sum (starRingEnd ℂ)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [conj_phase]
    congr 1
    ring
  rw [hconj, Complex.norm_conj]

/-- Upward shift: the integral over `(c+a)..(c+b)` of `f (t - c)` is the integral
over `a..b` of `f`. -/
private lemma integral_shift_pair {f : ℝ → ℂ} (a b c : ℝ) :
    ∫ t in (c + a)..(c + b), f (t - c) = ∫ u in a..b, f u := by
  rw [intervalIntegral.integral_comp_sub_right f c]
  simp

/-- General shift: the integral over `a..b` of `f (t - c)` is the integral over
`(a-c)..(b-c)` of `f`. -/
private lemma integral_shift_pair_low {f : ℝ → ℂ} (a b c : ℝ) :
    ∫ t in a..b, f (t - c) = ∫ u in (a - c)..(b - c), f u :=
  intervalIntegral.integral_comp_sub_right f c

/-- **Annulus model collapse (single center).** The model integrand
`K_n(t-c)² · e(-n t)` over the two annulus arms `c+h..c+H` and `c-H..c-h`
integrates to `e(-n c) · (kernelMass n H - kernelMass n h)`. -/
lemma annulus_model_pair (n : ℕ) (c h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) :
    (∫ t in (c + h)..(c + H),
        GoldbachExplicitModeledMajor.kernel n (t - c) ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t))
      + (∫ t in (c - H)..(c - h),
        GoldbachExplicitModeledMajor.kernel n (t - c) ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t))
      = GoldbachExplicitModeledMajor.phase (-(n:ℝ) * c)
        * (GoldbachExplicitModeledMajor.kernelMass n H
          - GoldbachExplicitModeledMajor.kernelMass n h) := by
  have hpt : ∀ u : ℝ, GoldbachExplicitModeledMajor.kernel n u ^ 2
        * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * (u + c))
      = GoldbachExplicitModeledMajor.phase (-(n:ℝ) * c)
        * ‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2 := by
    intro u
    have hph : GoldbachExplicitModeledMajor.phase (-(n:ℝ) * (u + c))
        = GoldbachExplicitModeledMajor.phase (-(n:ℝ) * u)
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * c) := by
      rw [phase_add]
      congr 1
      ring
    rw [hph, ← mul_assoc, mul_comm (GoldbachExplicitModeledMajor.kernel n u ^ 2
      * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * u))
      (GoldbachExplicitModeledMajor.phase (-(n:ℝ) * c)), kernel_sq_mul_phase_neg]
  have h1 : ∫ t in (c + h)..(c + H),
        GoldbachExplicitModeledMajor.kernel n (t - c) ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t)
      = ∫ u in h..H, GoldbachExplicitModeledMajor.phase (-(n:ℝ) * c)
          * ‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2 := by
    have hshift := integral_shift_pair (f := fun z : ℝ => GoldbachExplicitModeledMajor.kernel n z ^ 2
      * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * (z + c))) h H c
    simp only [sub_add_cancel] at hshift
    rw [hshift]
    exact intervalIntegral.integral_congr (fun u _ => hpt u)
  have h2 : ∫ t in (c - H)..(c - h),
        GoldbachExplicitModeledMajor.kernel n (t - c) ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t)
      = ∫ u in (-H)..(-h), GoldbachExplicitModeledMajor.phase (-(n:ℝ) * c)
          * ‖GoldbachExplicitModeledMajor.kernel n u‖ ^ 2 := by
    have hshift := integral_shift_pair_low (f := fun z : ℝ => GoldbachExplicitModeledMajor.kernel n z ^ 2
      * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * (z + c))) (c - H) (c - h) c
    simp only [sub_add_cancel] at hshift
    rw [show (c - H - c) = -H from by ring, show (c - h - c) = -h from by ring] at hshift
    rw [hshift]
    exact intervalIntegral.integral_congr (fun u _ => hpt u)
  rw [h1, h2, ← Complex.ofReal_sub, kernelMass_sub_intervals n h H hh hH,
    Complex.ofReal_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- **Annulus model collapse (single residue).** The pair of annulus arms centered
at the reduced fraction `a/q`. -/
lemma collapse_single (n q a : ℕ) (h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) :
    (∫ t in ((a:ℝ)/q + h)..((a:ℝ)/q + H),
        GoldbachExplicitModeledMajor.kernel n (t - (a:ℝ)/q) ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t))
      + (∫ t in ((a:ℝ)/q - H)..((a:ℝ)/q - h),
        GoldbachExplicitModeledMajor.kernel n (t - (a:ℝ)/q) ^ 2
          * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t))
      = GoldbachExplicitModeledMajor.phase (-(n:ℝ) * (a:ℝ) / q)
        * (GoldbachExplicitModeledMajor.kernelMass n H
          - GoldbachExplicitModeledMajor.kernelMass n h) := by
  rw [mul_div_assoc (-(n:ℝ)) (a:ℝ) q]
  exact annulus_model_pair n ((a:ℝ)/q) h H hh hH

/-- **Annulus model collapse.** Summing the model integrals over the reduced
residues `a ⊥ q` factors the character sum out of the (nonnegative) annulus mass. -/
lemma collapse_sum (n q : ℕ) (h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ t in ((a:ℝ)/q + h)..((a:ℝ)/q + H),
          GoldbachExplicitModeledMajor.kernel n (t - (a:ℝ)/q) ^ 2
            * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t))
        + (∫ t in ((a:ℝ)/q - H)..((a:ℝ)/q - h),
          GoldbachExplicitModeledMajor.kernel n (t - (a:ℝ)/q) ^ 2
            * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t)))
      = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          GoldbachExplicitModeledMajor.phase (-(n:ℝ) * (a:ℝ) / q))
        * (GoldbachExplicitModeledMajor.kernelMass n H
          - GoldbachExplicitModeledMajor.kernelMass n h) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => collapse_single n q a h H hh hH)

/-- **Ramanujan collapse.** The character sum in the collapse is exactly the
Ramanujan sum `c_q(n)`. -/
lemma collapse_sum_csum (n q : ℕ) (hq : 2 ≤ q) (h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ t in ((a:ℝ)/q + h)..((a:ℝ)/q + H),
          GoldbachExplicitModeledMajor.kernel n (t - (a:ℝ)/q) ^ 2
            * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t))
        + (∫ t in ((a:ℝ)/q - H)..((a:ℝ)/q - h),
          GoldbachExplicitModeledMajor.kernel n (t - (a:ℝ)/q) ^ 2
            * GoldbachExplicitModeledMajor.phase (-(n:ℝ) * t)))
      = csum q n * (GoldbachExplicitModeledMajor.kernelMass n H
          - GoldbachExplicitModeledMajor.kernelMass n h) := by
  rw [collapse_sum n q h H hh hH]
  have hnat : (-(n:ℤ)).natAbs = n := by rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hge := sum_GE_int_eq_csum q hq (-(n:ℤ))
  rw [hnat] at hge
  rw [← hge]
  refine congrArg (fun s => s * _) (Finset.sum_congr rfl (fun a _ => ?_))
  rw [phase_eq_GE]
  congr 1

/-- The annulus mass is nonnegative. -/
lemma annMass_nonneg (n : ℕ) (h H : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) :
    0 ≤ GoldbachExplicitModeledMajor.kernelMass n H
      - GoldbachExplicitModeledMajor.kernelMass n h :=
  sub_nonneg.mpr (GoldbachExplicitModeledMajor.kernelMass_mono hh hH n)

end KernelCollapse


/-! ### Outer-annulus mass bounds (T3′)

The outer annulus for modulus `q` lives at radii `Q·n^{1/6}/(qn) < |β| ≤ H/(qn)`.
Its kernel mass `annMassOuter n q` is nonnegative, bounded by a full period's
worth of mass (`n + 1`), and by its length times the kernel peak
`2·(H/(qn))·(n+1)²`.  These are the T3′ annulus-mass bounds used by the
wide-remainder outer-floor assembly. -/

section AnnMassBounds

/-- The outer-annulus kernel mass for modulus `q`: the Dirichlet-kernel mass
over the annulus `Q·n^{1/6}/(qn) < |β| ≤ H/(qn)`. -/
noncomputable def annMassOuter (n q : ℕ) : ℝ :=
  GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
    - GoldbachExplicitModeledMajor.kernelMass n
        ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))

/-- The outer-annulus half-width `H/(qn)` is at most `1/2`. -/
private lemma Hf_div_qn_le_half (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2 := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hn0 : (0:ℝ) < (n:ℝ) :=
    by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have hqn1 : (0:ℝ) < (q:ℝ)*(n:ℝ) := mul_pos hq0 hn0
  have hH : (Hf n:ℝ) < (n:ℝ)/2 := Hf_lt_half n hn
  have h1 : (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ ((n:ℝ)/2)/((q:ℝ)*(n:ℝ)) :=
    div_le_div_of_nonneg_right (le_of_lt hH) (le_of_lt hqn1)
  have h2 : ((n:ℝ)/2)/((q:ℝ)*(n:ℝ)) = 1/((2:ℝ)*q) := by
    field_simp [hn0.ne', hq0.ne']
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have h3 : (1:ℝ)/((2:ℝ)*q) ≤ 1/2 := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hq0) (by norm_num)]
    linarith
  calc (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ ((n:ℝ)/2)/((q:ℝ)*(n:ℝ)) := h1
    _ = 1/((2:ℝ)*q) := h2
    _ ≤ 1/2 := h3

/-- The inner annulus radius `Q·n^{1/6}/(qn)` is nonnegative. -/
private lemma annInner_nonneg (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    0 ≤ (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hn0 : (0:ℝ) < (n:ℝ) :=
    by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (le_of_lt (mul_pos hq0 hn0))

/-- The outer-annulus mass is nonnegative. -/
lemma annMassOuter_nonneg (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    0 ≤ annMassOuter n q :=
  annMass_nonneg n _ _ (annInner_nonneg n q hn hq) (annulus_radii_le n q hn hq)

/-- The outer-annulus mass is at most a full period's mass. -/
lemma annMassOuter_le_card (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    annMassOuter n q ≤ (n + 1 : ℝ) :=
  kernelMass_annulus_le_card n _ _ (annInner_nonneg n q hn hq)
    (annulus_radii_le n q hn hq) (Hf_div_qn_le_half n q hn hq)

/-- The outer-annulus mass is at most its length times the kernel peak. -/
lemma annMassOuter_le_length (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    annMassOuter n q ≤ 2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))) * ((n + 1 : ℝ) ^ 2) :=
  kernelMass_annulus_le_length n _ _ (annInner_nonneg n q hn hq)
    (annulus_radii_le n q hn hq)

end AnnMassBounds


section OddElim

/-- `GW k` vanishes off the primes. -/
private lemma GW_of_not_prime (k : ℕ) (hnp : ¬Nat.Prime k) : GW k = 0 := by
  simp only [GW]
  exact if_neg hnp

/-- A nonzero `GW` value forces primality. -/
private lemma prime_of_GW_ne_zero {k : ℕ} (h : GW k ≠ 0) : Nat.Prime k := by
  by_contra hnp
  exact h (GW_of_not_prime k hnp)

/-- Even primes are exactly `2`. -/
private lemma prime_even_eq_two (p : ℕ) (hp : Nat.Prime p) (h0 : p % 2 = 0) : p = 2 := by
  have hd : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2
  · exact absurd h1 (by norm_num)
  · exact h2.symm

/-- For an odd target `m`, any prime pair `(i, m-i)` must contain `2`. -/
private lemma pair_contains_two_of_odd {m i : ℕ} (hmodd : m % 2 = 1) (hip : Nat.Prime i)
    (hmp : Nat.Prime (m - i)) : i = 2 ∨ m - i = 2 := by
  have hpar : i % 2 = 0 ∨ (m - i) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl h
    · right
      have h1 : (m - i) % 2 = (m % 2 - i % 2) % 2 := by omega
      omega
  rcases hpar with h | h
  · exact Or.inl (prime_even_eq_two i hip h)
  · exact Or.inr (prime_even_eq_two (m - i) hmp h)

/-- Odd targets above `n+2` have no prime-pair representation inside the square
`[0,n]²`: an odd target forces one summand to be the even prime `2`, but `2 < m-n`. -/
lemma goldbachConv_eq_zero_of_odd_of_gt (n m : ℕ) (hmodd : m % 2 = 1) (hmlt : n + 2 < m) :
    goldbachConv n m = 0 := by
  unfold goldbachConv
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  by_cases hz : GW i * GW (m - i) = 0
  · exact hz
  · have hgi : GW i ≠ 0 := fun h => hz (by simp [h])
    have hgm : GW (m - i) ≠ 0 := fun h => hz (by simp [h])
    have hip := prime_of_GW_ne_zero hgi
    have hmp := prime_of_GW_ne_zero hgm
    rcases pair_contains_two_of_odd hmodd hip hmp with h | h
    · omega
    · omega

/-- Odd targets admit at most the representations `(2, m-2)` and `(m-2, 2)`,
so `G(m) ≤ 2·log 2·log n`. -/
lemma goldbachConv_odd_le (n m : ℕ) (hn : 0 < n) (hmodd : m % 2 = 1) :
    goldbachConv n m ≤ 2 * Real.log 2 * Real.log n := by
  unfold goldbachConv
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i ∈ (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n),
      GW i * GW (m - i) ≤ Real.log 2 * Real.log n := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    by_cases hz : GW i * GW (m - i) = 0
    · rw [hz]; positivity
    · have hgi : GW i ≠ 0 := fun h => hz (by simp [h])
      have hgm : GW (m - i) ≠ 0 := fun h => hz (by simp [h])
      have hip := prime_of_GW_ne_zero hgi
      have hmp := prime_of_GW_ne_zero hgm
      rcases pair_contains_two_of_odd hmodd hip hmp with h | h
      · have hie : GW i = Real.log 2 := by simp [GW, h, Nat.prime_two]
        have hlm : GW (m - i) = Real.log ((m - i : ℕ) : ℝ) := by simp [GW, hmp]
        have hpos : (0:ℝ) < ((m - i : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_le_of_lt (Nat.zero_le 1) hmp.one_lt)
        have hil : ((m - i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi.2.2
        calc GW i * GW (m - i) = Real.log 2 * Real.log ((m - i : ℕ) : ℝ) := by rw [hie, hlm]
          _ ≤ Real.log 2 * Real.log n :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hpos hil) hlogpos.le
      · have hm2 : GW (m - i) = Real.log 2 := by simp [GW, h, Nat.prime_two]
        have hli : GW i = Real.log ((i : ℕ) : ℝ) := by simp [GW, hip]
        have hpos : (0:ℝ) < ((i : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_le_of_lt (Nat.zero_le 1) hip.one_lt)
        have hil : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ hi.1)
        calc GW i * GW (m - i) = Real.log ((i : ℕ) : ℝ) * Real.log 2 := by rw [hli, hm2]
          _ ≤ Real.log n * Real.log 2 :=
            mul_le_mul_of_nonneg_right (Real.log_le_log hpos hil) hlogpos.le
          _ = Real.log 2 * Real.log n := mul_comm _ _
  have hsplit : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n),
      GW i * GW (m - i)) ≤ (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n),
      if i = 2 ∨ m - i = 2 then Real.log 2 * Real.log n else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hz : GW i * GW (m - i) = 0
    · rw [hz]; positivity
    · have hgi : GW i ≠ 0 := fun h => hz (by simp [h])
      have hgm : GW (m - i) ≠ 0 := fun h => hz (by simp [h])
      have hip := prime_of_GW_ne_zero hgi
      have hmp := prime_of_GW_ne_zero hgm
      rw [if_pos (pair_contains_two_of_odd hmodd hip hmp)]
      exact hterm i hi
  refine le_trans hsplit ?_
  have hcard : ((Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n)).filter
      (fun i => i = 2 ∨ m - i = 2) ⊆ {2, m - 2} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx.2 with h | h
    · omega
    · omega
  have hcount : (((Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n)).filter
      (fun i => i = 2 ∨ m - i = 2)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card hcard) ?_
    refine le_trans (Finset.card_insert_le 2 ({m - 2} : Finset ℕ)) ?_
    simp
  have hsum : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n),
      if i = 2 ∨ m - i = 2 then Real.log 2 * Real.log n else 0)
      = ((((Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n)).filter
          (fun i => i = 2 ∨ m - i = 2)).card : ℝ) * (Real.log 2 * Real.log n) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_assoc 2 (Real.log 2) (Real.log n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)

/-! ### Batch 2: the annulus-integral bound -/

/-- The sinc-type factor is bounded by `2/(π|j|)` for `j ≠ 0`. -/
private lemma abs_sincfac_le (j : ℤ) (hj : j ≠ 0) (A B : ℝ) :
    |((Real.sin (2 * Real.pi * j * A) - Real.sin (2 * Real.pi * j * B))
        / (Real.pi * j))| ≤ 2 / (Real.pi * |(j:ℝ)|) := by
  rw [abs_div]
  have h1 : |Real.sin (2 * Real.pi * j * A) - Real.sin (2 * Real.pi * j * B)| ≤ 2 := by
    have hsa := Real.abs_sin_le_one (2 * Real.pi * j * A)
    have hsb := Real.abs_sin_le_one (2 * Real.pi * j * B)
    calc |Real.sin (2 * Real.pi * j * A) - Real.sin (2 * Real.pi * j * B)|
        ≤ |Real.sin (2 * Real.pi * j * A)| + |Real.sin (2 * Real.pi * j * B)| :=
          abs_sub _ _
      _ ≤ 2 := by linarith
  have h2 : |(Real.pi * (j:ℝ))| = Real.pi * |(j:ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (le_of_lt (by positivity))

/-- The Ramanujan sum is bounded by the divisor sum of its gcd. -/
private lemma norm_csum_le (q k : ℕ) (hq : 0 < q) :
    ‖csum q k‖ ≤ (∑ d ∈ Nat.divisors (Nat.gcd q k), (d : ℝ)) := by
  rw [csum_eq_divisor_moebius q k hq]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun d hd => ?_
  have hnm := norm_mul ((↑(ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)) (((d : ℕ) : ℂ))
  rw [hnm, Complex.norm_intCast, Complex.norm_natCast]
  have hmu : |(ArithmeticFunction.moebius (q / d) : ℤ)| ≤ 1 :=
    ArithmeticFunction.abs_moebius_le_one
  have hmu0 : ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) ≤ 1 := by
    have h2 : ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)
        ≤ |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| := le_abs_self _
    rw [← Int.cast_abs] at h2
    exact le_trans h2 (by exact_mod_cast hmu)
  have hmu1 : |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast hmu
  calc |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| * ((d : ℕ) : ℝ)
      ≤ 1 * ((d : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hmu1 (by positivity)
    _ = ((d : ℕ) : ℝ) := by simp

/-- Double-counting: the divisor sums of `gcd(q,k)` over `q ≤ X` are at most `X²`. -/
private lemma sum_norm_csum_le_sq (X k : ℕ) (hX : 0 < X) :
    (∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Nat.divisors (Nat.gcd q k), (d : ℝ)) ≤ ((X * X : ℕ) : ℝ) := by
  have hsub : ∀ q ∈ Finset.Icc 1 X,
      (∑ d ∈ Nat.divisors (Nat.gcd q k), (d : ℝ)) ≤ (∑ d ∈ Nat.divisors q, (d : ℝ)) := by
    intro q hq
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.dvd_trans hd.1 (Nat.gcd_dvd_left q k),
        Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hq).1⟩
    · intro i _ _
      positivity
  have hσeq : ∀ q ∈ Finset.Icc 1 X,
      (∑ d ∈ Nat.divisors q, (d : ℝ)) = ∑ d ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0 := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
    have hdivq : Nat.divisors q = (Finset.Icc 1 X).filter (fun d => d ∣ q) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        have hd1 : 0 < d := Nat.pos_of_dvd_of_pos h.1 (by omega)
        have hdX : d ≤ X := Nat.le_trans (Nat.le_of_dvd (by omega) h.1) hq2
        exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (ne_of_gt hd1), hdX⟩, h.1⟩
      · intro h
        exact ⟨h.2, by omega⟩
    rw [hdivq, ← Finset.sum_filter]
  have h2 : (∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Nat.divisors q, (d : ℝ))
      = ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0 :=
    Finset.sum_congr rfl fun q hq => hσeq q hq
  have h3 : (∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0)
      = ∑ d ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0 :=
    Finset.sum_comm
  have hcardd : ∀ d ∈ Finset.Icc 1 X,
      ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card = X / d := by
    intro d hd
    have hic : (Finset.Icc 1 X).filter (fun q => d ∣ q)
        = (Finset.Ioc 0 X).filter (fun q => d ∣ q) := by
      refine Finset.ext fun q => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hic, Nat.Ioc_filter_dvd_card_eq_div]
  have h4 : ∀ d ∈ Finset.Icc 1 X,
      (∑ q ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0) ≤ (X : ℝ) := by
    intro d hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardd d hd]
    exact_mod_cast Nat.div_mul_le_self X d
  have h5 : (∑ d ∈ Finset.Icc 1 X, (X : ℝ)) = ((X * X : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hXX : X + 1 - 1 = X := by omega
    rw [hXX, Nat.cast_mul]
  calc (∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Nat.divisors (Nat.gcd q k), (d : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Nat.divisors q, (d : ℝ) :=
        Finset.sum_le_sum fun q hq => hsub q hq
    _ = ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0 := h2
    _ = ∑ d ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 X, if d ∣ q then (d : ℝ) else 0 := h3
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) := Finset.sum_le_sum fun d hd => h4 d hd
    _ = ((X * X : ℕ) : ℝ) := h5

/-! ### Batch 3: the target annulus-integral bound -/

set_option maxHeartbeats 1600000 in
/-- The real part of the outer-target oscillatory integral is bounded by
`2·Q₁²/(π|j|)` for `j ≠ 0`. -/
lemma abs_annInt_re_target_le (n : ℕ) (hn : 2^63 ≤ n) (j : ℤ) (hj : j ≠ 0) :
    |(annInt j (remainderRegion n \ innerRegion n)).re|
      ≤ 2 * (Q1f n * Q1f n) / (Real.pi * |(j:ℝ)|) := by
  have hper : ∀ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
      ‖csum q j.natAbs * ↑(if j = 0 then
          2 * ((Hf n:ℝ) / ((q:ℝ) * (n:ℝ)) - (Qf n:ℝ) * (n:ℝ)^(1/6:ℝ) / ((q:ℝ) * (n:ℝ)))
        else
          (Real.sin (2 * Real.pi * j * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) -
            Real.sin (2 * Real.pi * j * ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))))) /
          (Real.pi * j))‖
        ≤ (∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ))
            * ((2:ℝ) / (Real.pi * |(j:ℝ)|)) := by
    intro q hq
    have hq1 : Qf n + 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [norm_mul, Complex.norm_real, if_neg hj]
    exact mul_le_mul (norm_csum_le q j.natAbs (by omega)) (abs_sincfac_le j hj _ _)
      (by positivity) (by positivity)
  rw [annInt_outerPhi n hn j]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun q hq => hper q hq) ?_
  have hQ1pos : 0 < Q1f n := lt_trans (by norm_num : (0:ℕ) < 4) (four_lt_Q1f n hn)
  have hc : (0:ℝ) ≤ 2 / (Real.pi * |(j:ℝ)|) := by positivity
  have hsub : Finset.Icc (Qf n + 1) (Q1f n) ⊆ Finset.Icc 1 (Q1f n) :=
    Finset.Icc_subset_Icc (Nat.succ_le_succ (Nat.zero_le _)) (le_refl _)
  have hsub' : (∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
      ∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ))
      ≤ (∑ q ∈ Finset.Icc 1 (Q1f n), ∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have hsq := sum_norm_csum_le_sq (Q1f n) j.natAbs hQ1pos
  have hkey : (∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
        (∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ)) * (2 / (Real.pi * |(j:ℝ)|)))
      ≤ ((Q1f n * Q1f n : ℕ) : ℝ) * (2 / (Real.pi * |(j:ℝ)|)) := by
    calc (∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
          (∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ)) * (2 / (Real.pi * |(j:ℝ)|)))
        = (∑ q ∈ Finset.Icc (Qf n + 1) (Q1f n),
            ∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ)) * (2 / (Real.pi * |(j:ℝ)|)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ q ∈ Finset.Icc 1 (Q1f n),
            ∑ d ∈ Nat.divisors (Nat.gcd q j.natAbs), (d : ℝ)) * (2 / (Real.pi * |(j:ℝ)|)) :=
          mul_le_mul_of_nonneg_right hsub' hc
      _ ≤ ((Q1f n * Q1f n : ℕ) : ℝ) * (2 / (Real.pi * |(j:ℝ)|)) :=
          mul_le_mul_of_nonneg_right hsq hc
  refine le_trans hkey ?_
  have halg : (2:ℝ) * ((Q1f n:ℝ) * (Q1f n:ℝ)) / (Real.pi * |(j:ℝ)|)
      = ((Q1f n * Q1f n : ℕ) : ℝ) * (2 / (Real.pi * |(j:ℝ)|)) := by
    rw [Nat.cast_mul]; ring
  rw [halg]


/-! ### Batch 4: dyadic harmonic bound -/

/-- Dyadic-block bound on the harmonic sum: `∑_{j=1}^{n} 1/j ≤ log₂ n + 1`. -/
private lemma harmonic_le_dyadic (k : ℕ) : ∀ n : ℕ, n < 2 ^ (k + 1) →
    (∑ j ∈ Finset.Icc (1:ℕ) n, (1:ℝ) / j) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero =>
    intro n hn
    rcases n with _ | _ | m
    · simp
    · simp only [Finset.Icc_self, Finset.sum_singleton, one_div_one]
      norm_num
    · omega
  | succ k ih =>
    intro n hn
    have hpos : (0:ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rcases Nat.lt_or_ge n (2 ^ (k + 1)) with h | h
    · refine le_trans (ih n h) (by norm_num)
    · have h2n : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      have hunion : Finset.Icc (1:ℕ) n
          = Finset.Icc (1:ℕ) (2 ^ (k + 1) - 1) ∪ Finset.Icc (2 ^ (k + 1) : ℕ) n := by
        refine Finset.ext fun j => ?_
        rw [Finset.mem_Icc, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc (1:ℕ) (2 ^ (k + 1) - 1))
          (Finset.Icc (2 ^ (k + 1) : ℕ) n) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          rw [Finset.mem_Icc] at h1 h2
          omega
      have h1 : (∑ j ∈ Finset.Icc (1:ℕ) (2 ^ (k + 1) - 1), (1:ℝ) / j) ≤ ((k + 1 : ℕ) : ℝ) := by
        refine le_trans (ih (2 ^ (k + 1) - 1) (by have := Nat.two_pow_pos (k + 1); omega)) ?_
        rw [Nat.cast_succ]
      have h2 : (∑ j ∈ Finset.Icc (2 ^ (k + 1) : ℕ) n, (1:ℝ) / j) ≤ 1 := by
        have hstep : ∀ j ∈ Finset.Icc (2 ^ (k + 1) : ℕ) n,
            (1:ℝ) / j ≤ 1 / ((2 ^ (k + 1) : ℕ) : ℝ) := by
          intro j hj
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
        refine le_trans (Finset.sum_le_sum hstep) ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, mul_one_div, div_le_one hpos]
        have hc : ((n + 1 - 2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          have h7 : n + 1 ≤ 2 ^ (k + 2) := by omega
          rw [h2n] at h7
          have h8 : n + 1 - 2 ^ (k + 1) ≤ 2 ^ (k + 1) := by omega
          exact_mod_cast h8
        exact hc
      rw [hunion, Finset.sum_union hdisj]
      linarith

/-! ### Batch 4b: `(log₂ n)² ≤ n^{1/4}` for `n ≥ 2^48` -/

/-- Dyadic-step squares stay below the corresponding power of two: `(52+4j)² ≤ 2^{12+j}`. -/
private lemma sq_le_two_pow_quarter (j : ℕ) :
    ((52 + 4 * j : ℕ) : ℝ) ^ 2 ≤ ((2 ^ (12 + j) : ℕ) : ℝ) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hpown : 2 ^ (13 + j) = 2 * 2 ^ (12 + j) := by
      have h1 : 13 + j = (12 + j) + 1 := by omega
      rw [h1, pow_succ']
    have hpow : ((2 ^ (13 + j) : ℕ) : ℝ) = 2 * ((2 ^ (12 + j) : ℕ) : ℝ) := by
      rw [hpown, Nat.cast_mul]
      push_cast <;> ring
    have hxfour : ((52 + 4 * (j + 1) : ℕ) : ℝ) = ((52 + 4 * j : ℕ) : ℝ) + 4 := by
      push_cast <;> ring
    have hx : (52:ℝ) ≤ ((52 + 4 * j : ℕ) : ℝ) := by
      have h2 : ((52 + 4 * j : ℕ) : ℝ) = 52 + ((4 * j : ℕ) : ℝ) := by push_cast <;> ring
      rw [h2]
      have h3 : (0:ℝ) ≤ ((4 * j : ℕ) : ℝ) := Nat.cast_nonneg (4 * j)
      linarith
    have hprod : 0 ≤ (((52 + 4 * j : ℕ) : ℝ) - 52) * ((52 + 4 * j : ℕ) : ℝ) := by
      apply mul_nonneg <;> linarith
    have hx8 : 8 * ((52 + 4 * j : ℕ) : ℝ) + 16 ≤ ((52 + 4 * j : ℕ) : ℝ) ^ 2 := by
      nlinarith [hprod]
    have hexp : (((52 + 4 * j : ℕ) : ℝ) + 4) ^ 2
        = ((52 + 4 * j : ℕ) : ℝ) ^ 2 + 8 * ((52 + 4 * j : ℕ) : ℝ) + 16 := by ring
    have hpow2 : ((2 ^ (12 + (j + 1)) : ℕ) : ℝ) = ((2 ^ (13 + j) : ℕ) : ℝ) := by
      have h13 : 12 + (j + 1) = 13 + j := by omega
      rw [h13]
    rw [hxfour, hexp, hpow2]
    calc ((52 + 4 * j : ℕ) : ℝ) ^ 2 + 8 * ((52 + 4 * j : ℕ) : ℝ) + 16
        ≤ ((52 + 4 * j : ℕ) : ℝ) ^ 2 + ((52 + 4 * j : ℕ) : ℝ) ^ 2 := by linarith
      _ = 2 * ((52 + 4 * j : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 2 * ((2 ^ (12 + j) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((2 ^ (13 + j) : ℕ) : ℝ) := hpow.symm

/-- For `n ≥ 2^48`, `(log₂ n)² ≤ n^{1/4}`. -/
private lemma log_sq_le_rpow_quarter (n : ℕ) (hn : 2 ^ 48 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1:ℝ) / 4) := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    norm_num at hn
  have h2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h48 : 48 ≤ Nat.log 2 n := by
    have h1 : Nat.log 2 (2 ^ 48) ≤ Nat.log 2 n := Nat.log_mono_right hn
    rw [Nat.log_pow (by norm_num : 1 < 2) 48] at h1
    exact h1
  have hdm := Nat.div_add_mod (Nat.log 2 n) 4
  have hmod := Nat.mod_lt (Nat.log 2 n) (by norm_num : (0:ℕ) < 4)
  have hL4 : 12 ≤ Nat.log 2 n / 4 := by omega
  set j := Nat.log 2 n / 4 - 12 with hjdef
  have hA : 48 + 4 * j ≤ Nat.log 2 n := by omega
  have hB : Nat.log 2 n ≤ 51 + 4 * j := by omega
  have h52 : ((Nat.log 2 n : ℕ) : ℝ) ≤ ((52 + 4 * j : ℕ) : ℝ) := by
    have h52n : Nat.log 2 n ≤ 52 + 4 * j := by omega
    exact_mod_cast h52n
  have hLpos : (0:ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by positivity
  have hstep1 : ((Nat.log 2 n : ℕ) : ℝ) ^ 2 ≤ ((52 + 4 * j : ℕ) : ℝ) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul h52 h52 (by positivity) (by positivity)
  have hstep2 : ((52 + 4 * j : ℕ) : ℝ) ^ 2 ≤ ((2 ^ (12 + j) : ℕ) : ℝ) := sq_le_two_pow_quarter j
  have hstep3 : ((2 ^ (12 + j) : ℕ) : ℝ) ≤ (2:ℝ) ^ (((12 + j : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast le_rfl
  have hj : ((12 + j : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    have hcast : ((48 + 4 * j : ℕ) : ℝ) = ((12 + j : ℕ) : ℝ) * 4 := by push_cast <;> ring
    rw [← hcast]
    exact_mod_cast hA
  have hstep4 : (2:ℝ) ^ (((12 + j : ℕ) : ℝ)) ≤ (2:ℝ) ^ (((Nat.log 2 n : ℕ) : ℝ) / 4) := by
    rw [Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)]
    exact hj
  have hconv : (2:ℝ) ^ (((Nat.log 2 n : ℕ) : ℝ) / 4)
      = (((2 ^ Nat.log 2 n : ℕ) : ℝ)) ^ ((1:ℝ) / 4) := by
    have h1 : (((2 ^ Nat.log 2 n : ℕ) : ℝ)) = (2:ℝ) ^ ((Nat.log 2 n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast <;> ring
    rw [h1, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) ((Nat.log 2 n : ℕ):ℝ) ((1:ℝ)/4),
      mul_one_div]
  have hstep5 : (((2 ^ Nat.log 2 n : ℕ) : ℝ)) ^ ((1:ℝ) / 4) ≤ ((n : ℕ) : ℝ) ^ ((1:ℝ) / 4) := by
    have hle : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h2L
    exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  calc ((Nat.log 2 n : ℕ) : ℝ) ^ 2 ≤ ((52 + 4 * j : ℕ) : ℝ) ^ 2 := hstep1
    _ ≤ ((2 ^ (12 + j) : ℕ) : ℝ) := hstep2
    _ ≤ (2:ℝ) ^ (((12 + j : ℕ) : ℝ)) := hstep3
    _ ≤ (2:ℝ) ^ (((Nat.log 2 n : ℕ) : ℝ) / 4) := hstep4
    _ = (((2 ^ Nat.log 2 n : ℕ) : ℝ)) ^ ((1:ℝ) / 4) := hconv
    _ ≤ ((n : ℕ) : ℝ) ^ ((1:ℝ) / 4) := hstep5

/-! ### Batch 4c: the odd-part lower bound -/

/-- The representation count is nonnegative. -/
lemma goldbachConv_nonneg (n m : ℕ) : 0 ≤ goldbachConv n m := by
  unfold goldbachConv
  exact Finset.sum_nonneg fun i _ => mul_nonneg (GW_nonneg i) (GW_nonneg (m - i))

/-- Reindexing: the sum of `1/|n-m|` over odd `m ∈ [0,2n]` is at most twice the
harmonic sum: each odd distance `j ≤ n` is realized by at most two targets. -/
private lemma odd_inv_sum_le_harmonic (n : ℕ) (hn : 0 < n) (heven : Even n) :
    (∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
        1 / |(((n:ℤ) - (m:ℤ)) : ℝ)|)
      ≤ 2 * (∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ))) := by
  classical
  have hnmod2 : n % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
  have hMmem : ∀ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      m ≤ 2 * n ∧ m % 2 = 1 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨by omega, hm.2⟩
  have hne : ∀ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1), m ≠ n := by
    intro m hm
    have h2 := (hMmem m hm).2
    omega
  have hdm : ∀ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      1 ≤ Int.natAbs ((n:ℤ) - (m:ℤ)) ∧ Int.natAbs ((n:ℤ) - (m:ℤ)) ≤ n := by
    intro m hm
    have hm2 := hne m hm
    have hle := (hMmem m hm).1
    rcases Nat.le_total m n with h | h
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
      constructor <;> omega
    · rw [Int.natAbs_natCast_sub_natCast_of_le h]
      constructor <;> omega
  have hrd : ∀ m : ℕ,
      |(((n:ℤ) - (m:ℤ)) : ℝ)| = ((Int.natAbs ((n:ℤ) - (m:ℤ)) : ℕ) : ℝ) := by
    intro m
    rcases Nat.le_total m n with h | h
    · push_cast
      have hnn : (0:ℝ) ≤ (n:ℝ) - (m:ℝ) := by linarith [Nat.cast_le (α := ℝ).mpr h]
      rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.cast_sub (R := ℝ) h,
        abs_of_nonneg hnn]
    · push_cast
      have hnn : ((n:ℝ) - (m:ℝ)) ≤ 0 := by linarith [Nat.cast_le (α := ℝ).mpr h]
      rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.cast_sub (R := ℝ) h,
        abs_of_nonpos hnn]
      ring
  have hexpand : ∀ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      1 / |(((n:ℤ) - (m:ℤ)) : ℝ)|
        = ∑ j ∈ Finset.Icc 1 n, (if Int.natAbs ((n:ℤ) - (m:ℤ)) = j then 1 / ((j:ℝ)) else 0) := by
    intro m hm
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_Icc.mpr (hdm m hm)), hrd m]
  have hcard : ∀ j ∈ Finset.Icc 1 n,
      (((Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1)).filter
        (fun (m : ℕ) => Int.natAbs ((n:ℤ) - (m:ℤ)) = j)).card ≤ 2 := by
    intro j hj
    have hsub : ((Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1)).filter
        (fun (m : ℕ) => Int.natAbs ((n:ℤ) - (m:ℤ)) = j)
        ⊆ insert (n - j) ({n + j} : Finset ℕ) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.le_total m n with h | h
      · rw [Int.natAbs_natCast_sub_natCast_of_ge h] at hm
        left
        omega
      · rw [Int.natAbs_natCast_sub_natCast_of_le h] at hm
        right
        omega
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
  calc (∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
          1 / |(((n:ℤ) - (m:ℤ)) : ℝ)|)
      = ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
          ∑ j ∈ Finset.Icc 1 n, (if Int.natAbs ((n:ℤ) - (m:ℤ)) = j then 1 / ((j:ℝ)) else 0) :=
        Finset.sum_congr rfl (fun m hm => hexpand m hm)
    _ = ∑ j ∈ Finset.Icc 1 n,
          ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
            (if Int.natAbs ((n:ℤ) - (m:ℤ)) = j then 1 / ((j:ℝ)) else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 n, 2 * (1 / ((j:ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard j hj)) (by positivity)
    _ = 2 * (∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ))) := by rw [Finset.mul_sum]

/-- The odd-`m` part of the off-diagonal sum dominates `-(32·log 2/π)·n^{11/12}`. -/
lemma odd_part_neg_bound (n : ℕ) (hn : 2 ^ 63 ≤ n) (heven : Even n) :
    -(32 * Real.log 2 / Real.pi) * (n:ℝ) ^ (11 / 12 : ℝ)
      ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
        goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  classical
  have hn0 : 0 < n := by have := Nat.two_pow_pos 63; omega
  have hnne : n ≠ 0 := fun h => by rw [h] at hn; norm_num at hn
  have hnmod2 : n % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
  set k := Nat.log 2 n with hkdef
  have hk1 : 1 ≤ k := by
    have h := Nat.log_mono_right (b := 2) (n := 2) (m := n)
      (le_trans (by norm_num : (2:ℕ) ≤ 2 ^ 63) hn)
    rw [show Nat.log 2 2 = 1 from by decide] at h
    exact h
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlognn : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2 ^ 63) hn))
  -- harmonic bound on ∑ 1/j
  have hhar : (∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ))) ≤ ((k:ℝ) + 1) :=
    harmonic_le_dyadic k n (by rw [← Nat.succ_eq_add_one]; exact Nat.lt_pow_succ_log_self (by norm_num) n)
  have hS : (∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      1 / |(((n:ℤ) - (m:ℤ)) : ℝ)|) ≤ 2 * ((k:ℝ) + 1) :=
    le_trans (odd_inv_sum_le_harmonic n hn0 heven) (mul_le_mul_of_nonneg_left hhar (by norm_num))
  -- pointwise bound on each odd summand
  have hpoint : ∀ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re
        ≥ -((2 * Real.log 2 * Real.log n) *
              (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / (Real.pi * |(((n:ℤ) - (m:ℤ)) : ℝ)|))) := by
    intro m hm
    have hm1 : m % 2 = 1 := (Finset.mem_filter.mp hm).2
    have hne : m ≠ n := by omega
    have hj : ((m:ℤ) - (n:ℤ)) ≠ 0 := by omega
    have hG : goldbachConv n m ≤ 2 * Real.log 2 * Real.log n := goldbachConv_odd_le n m hn0 hm1
    have habs := abs_annInt_re_target_le n hn ((m:ℤ) - (n:ℤ)) hj
    rw [Int.cast_sub, abs_sub_comm (((m:ℤ):ℝ)) (((n:ℤ):ℝ))] at habs
    have hGnn : 0 ≤ goldbachConv n m := goldbachConv_nonneg n m
    have hre1 : -|(annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re|
        ≤ (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re :=
      (abs_le.mp (le_refl _)).1
    have hkey : goldbachConv n m * |(annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re|
        ≤ (2 * Real.log 2 * Real.log n) *
          (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / (Real.pi * |(((n:ℤ) - (m:ℤ)) : ℝ)|)) := by
      refine mul_le_mul hG ?_ (abs_nonneg _) (mul_nonneg (by linarith) hlognn)
      exact habs
    calc goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re
        ≥ goldbachConv n m * (-|(annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re|) :=
          mul_le_mul_of_nonneg_left hre1 hGnn
      _ = -(goldbachConv n m * |(annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re|) := by
          ring
      _ ≥ -((2 * Real.log 2 * Real.log n) *
              (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / (Real.pi * |(((n:ℤ) - (m:ℤ)) : ℝ)|))) :=
          neg_le_neg_iff.mpr hkey
  -- sum the pointwise bounds
  have hQ1nn : 0 ≤ (Q1f n : ℝ) := by positivity
  have hnR : 0 ≤ (n:ℝ) := by positivity
  have hnR0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  have hApos : 0 ≤ (2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / Real.pi) :=
    mul_nonneg (mul_nonneg (by linarith) hlognn)
      (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hQ1nn hQ1nn)) Real.pi_pos.le)
  have hsum : (∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re)
      ≥ -((2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / Real.pi) *
          (∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
            1 / |(((n:ℤ) - (m:ℤ)) : ℝ)|)) := by
    refine le_trans ?_ (Finset.sum_le_sum (fun m hm => hpoint m hm))
    rw [Finset.sum_neg_distrib, neg_le_neg_iff, Finset.mul_sum]
    exact Finset.sum_le_sum (fun m _ => le_of_eq (by ring))
  have hmid : -((2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / Real.pi) *
        (2 * ((k:ℝ) + 1)))
      ≤ -((2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)) / Real.pi) *
          (∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
            1 / |(((n:ℤ) - (m:ℤ)) : ℝ)|)) := by
    rw [neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hS hApos
  refine le_trans ?_ (le_trans hmid hsum)
  · -- numeric chain: (2ln2·ln n)·(2Q₁²)·2(k+1)/π ≤ (32ln2/π)·n^{11/12}
    have hln2le : Real.log 2 ≤ 1 := by
      have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2) Real.exp_one_gt_two
      rw [Real.log_exp 1] at h
      exact le_of_lt h
    have hlt : n < 2 ^ (k + 1) := by
      rw [← Nat.succ_eq_add_one]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hlnn : Real.log n ≤ ((k:ℝ) + 1) := by
      have hltR : (n:ℝ) < (2:ℝ) ^ (k + 1) := by exact_mod_cast hlt
      have h2 : Real.log ((2:ℝ) ^ (k + 1)) = ((k:ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow]; push_cast; ring
      have h4 : ((k:ℝ) + 1) * Real.log 2 ≤ ((k:ℝ) + 1) := by
        linarith [mul_le_mul_of_nonneg_left hln2le (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)]
      have hloglt : Real.log ↑n < Real.log ((2:ℝ) ^ (k + 1)) := Real.log_lt_log hnR0 hltR
      rw [h2] at hloglt
      linarith
    have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
    have hkk : ((k:ℝ) + 1) ≤ 2 * (k:ℝ) := by linarith
    have hbd : Real.log n * ((k:ℝ) + 1) ≤ 4 * (k:ℝ) ^ 2 := by
      have h1 : Real.log n * ((k:ℝ) + 1) ≤ ((k:ℝ) + 1) * ((k:ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hlnn (by positivity)
      calc Real.log n * ((k:ℝ) + 1) ≤ ((k:ℝ) + 1) * ((k:ℝ) + 1) := h1
        _ ≤ (2 * (k:ℝ)) * (2 * (k:ℝ)) := mul_le_mul hkk hkk (by positivity) (by positivity)
        _ = 4 * (k:ℝ) ^ 2 := by ring
    have hk48 : 2 ^ 48 ≤ n := le_trans (by norm_num : (2:ℕ) ^ 48 ≤ 2 ^ 63) hn
    have hk2 : ((k:ℝ) ^ 2) ≤ (n:ℝ) ^ ((1:ℝ) / 4) := log_sq_le_rpow_quarter n hk48
    have hQ1le : (Q1f n : ℝ) ≤ (n:ℝ) ^ ((1:ℝ) / 3) := Nat.floor_le (by positivity)
    have hQ12 : ((Q1f n : ℝ) * (Q1f n : ℝ)) ≤ (n:ℝ) ^ ((2:ℝ) / 3) := by
      have h1 : ((Q1f n : ℝ) * (Q1f n : ℝ)) ≤ ((n:ℝ) ^ ((1:ℝ) / 3)) * ((n:ℝ) ^ ((1:ℝ) / 3)) :=
        mul_le_mul hQ1le hQ1le (by positivity) (by positivity)
      refine le_trans h1 ?_
      rw [← Real.rpow_add hnR0, show (1:ℝ) / 3 + 1 / 3 = 2 / 3 from by norm_num]
    have hlim : (n:ℝ) ^ ((1:ℝ) / 4) * (n:ℝ) ^ ((2:ℝ) / 3) = (n:ℝ) ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hnR0, show (1:ℝ) / 4 + 2 / 3 = 11 / 12 from by norm_num]
    have hmain : (2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) * (2 * ((k:ℝ) + 1))
        ≤ 32 * Real.log 2 * (n:ℝ) ^ (11 / 12 : ℝ) := by
      have hE : (2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) * (2 * ((k:ℝ) + 1))
          = 8 * Real.log 2 * (Real.log n * ((k:ℝ) + 1)) * ((Q1f n : ℝ) * (Q1f n : ℝ)) := by ring
      have h82nn : 0 ≤ 8 * Real.log 2 := mul_nonneg (by norm_num) hlog2pos.le
      have h842 : 8 * Real.log 2 * (4 * (k:ℝ) ^ 2) * ((Q1f n : ℝ) * (Q1f n : ℝ))
          = 32 * Real.log 2 * ((k:ℝ) ^ 2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) := by ring
      have h32ln : 0 ≤ 32 * Real.log 2 := mul_nonneg (by norm_num) hlog2pos.le
      have hn14 : 0 ≤ (n:ℝ) ^ ((1:ℝ) / 4) := Real.rpow_nonneg hnR _
      calc (2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) * (2 * ((k:ℝ) + 1))
          = 8 * Real.log 2 * (Real.log n * ((k:ℝ) + 1)) * ((Q1f n : ℝ) * (Q1f n : ℝ)) := hE
        _ ≤ 8 * Real.log 2 * (4 * (k:ℝ) ^ 2) * ((Q1f n : ℝ) * (Q1f n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd h82nn)
              (mul_nonneg hQ1nn hQ1nn)
        _ = 32 * Real.log 2 * ((k:ℝ) ^ 2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) := h842
        _ ≤ 32 * Real.log 2 * ((n:ℝ) ^ ((1:ℝ) / 4) * (n:ℝ) ^ ((2:ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hk2 hQ12 (mul_nonneg hQ1nn hQ1nn) hn14) h32ln
        _ = 32 * Real.log 2 * (n:ℝ) ^ (11 / 12 : ℝ) := by rw [hlim]
    have hstep3 : ((2 * Real.log 2 * Real.log n) * ((2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) / Real.pi))
        * (2 * ((k:ℝ) + 1)) ≤ (32 * Real.log 2 / Real.pi) * (n:ℝ) ^ (11 / 12 : ℝ) := by
      have hπpos : 0 < Real.pi := Real.pi_pos
      have hform : ((2 * Real.log 2 * Real.log n) * ((2 * ((Q1f n : ℝ) * (Q1f n : ℝ))) / Real.pi))
          * (2 * ((k:ℝ) + 1))
          = ((2 * Real.log 2 * Real.log n) * (2 * ((Q1f n : ℝ) * (Q1f n : ℝ)))
            * (2 * ((k:ℝ) + 1))) / Real.pi := by ring
      rw [hform]
      exact le_trans (div_le_div_of_nonneg_right hmain hπpos.le) (le_of_eq (by ring))
    rw [neg_mul]
    exact neg_le_neg_iff.mpr hstep3

/-- **Absorption.** For even `n` above the threshold `2^(60+12·⌈1/e⌉)`, the odd-`m`
part of the off-diagonal sum is bounded below by `-(e/3)·n`. -/
lemma odd_part_bound (n : ℕ) (heven : Even n) {e : ℝ} (he : 0 < e)
    (hbig : 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n) :
    -(e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  classical
  set c := Nat.ceil (1 / e) with hcdef
  have hc1 : 1 ≤ c := Nat.one_le_ceil_iff.mpr (div_pos (by norm_num) he)
  have h63 : 2 ^ 63 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2)
      (show 63 ≤ 60 + 12 * c from by omega)) hbig
  have hn0 : 0 < n := by have := Nat.two_pow_pos 63; omega
  have hnR0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  have hneg := odd_part_neg_bound n h63 heven
  have hln2lt : Real.log 2 < 1 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2) Real.exp_one_gt_two
    rw [Real.log_exp 1] at h
    exact h
  have hceil : (1:ℝ) / e ≤ (c:ℝ) := Nat.le_ceil _
  have h2c : c ≤ 2 ^ c := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : (1:ℕ) < 2))
  have hE2 : (1:ℝ) ≤ e * (2:ℝ) ^ ((c:ℝ)) := by
    have hcast : ((2 ^ c : ℕ) : ℝ) = (2:ℝ) ^ ((c:ℝ)) := by
      rw [Nat.cast_pow, show ((2:ℕ):ℝ) = 2 from by norm_num, ← Real.rpow_natCast]
    have hec : (1:ℝ) ≤ e * (c:ℝ) := by
      have h1 : (1:ℝ) / e * e ≤ (c:ℝ) * e := mul_le_mul_of_nonneg_right hceil he.le
      rwa [one_div_mul_cancel (ne_of_gt he), mul_comm (c:ℝ) e] at h1
    calc (1:ℝ) ≤ e * (c:ℝ) := hec
      _ ≤ e * ((2 ^ c : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h2c) he.le
      _ = e * (2:ℝ) ^ ((c:ℝ)) := by rw [hcast]
  have hroot : ((2 ^ (60 + 12 * c) : ℕ) : ℝ) ^ ((1:ℝ)/12) ≤ (n:ℝ) ^ ((1:ℝ)/12) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbig) (by positivity)
  have hrootid : ((2 ^ (60 + 12 * c) : ℕ) : ℝ) ^ ((1:ℝ)/12) = (2:ℝ) ^ ((5:ℝ) + (c:ℝ)) := by
    have hexp : (((60 + 12 * c : ℕ) : ℝ) * ((1:ℝ)/12)) = (5:ℝ) + (c:ℝ) := by push_cast; ring
    rw [Nat.cast_pow, show ((2:ℕ):ℝ) = 2 from by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), hexp]
  have hkey : (32 * Real.log 2 / Real.pi) ≤ (e / 3) * ((n:ℝ) ^ ((1:ℝ)/12)) := by
    have hpi : (32:ℝ) * Real.log 2 / Real.pi ≤ 32 / 3 := by
      refine le_trans (show (32:ℝ) * Real.log 2 / Real.pi ≤ 32 / Real.pi from
        div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    have hmid : (32 / 3) * (e * (2:ℝ) ^ ((c:ℝ))) = (e / 3) * ((2:ℝ) ^ ((5:ℝ) + (c:ℝ))) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), show (2:ℝ) ^ (5:ℝ) = 32 from by norm_num]
      ring
    calc (32 * Real.log 2 / Real.pi) ≤ 32 / 3 := hpi
      _ = (32 / 3) * 1 := by ring
      _ ≤ (32 / 3) * (e * (2:ℝ) ^ ((c:ℝ))) := mul_le_mul_of_nonneg_left hE2 (by norm_num)
      _ = (e / 3) * ((2:ℝ) ^ ((5:ℝ) + (c:ℝ))) := hmid
      _ = (e / 3) * ((2 ^ (60 + 12 * c) : ℕ) : ℝ) ^ ((1:ℝ)/12) := by rw [hrootid]
      _ ≤ (e / 3) * ((n:ℝ) ^ ((1:ℝ)/12)) :=
          mul_le_mul_of_nonneg_left hroot (div_nonneg he.le (by norm_num))
  have habs : (32 * Real.log 2 / Real.pi) * ((n:ℝ) ^ ((11:ℝ)/12)) ≤ (e / 3) * (n:ℝ) := by
    have hsplit : (n:ℝ) ^ ((1:ℝ)/12) * (n:ℝ) ^ ((11:ℝ)/12) = (n:ℝ) := by
      rw [← Real.rpow_add hnR0, show (1:ℝ)/12 + 11/12 = 1 from by norm_num, Real.rpow_one]
    calc (32 * Real.log 2 / Real.pi) * ((n:ℝ) ^ ((11:ℝ)/12))
        ≤ (e / 3) * ((n:ℝ) ^ ((1:ℝ)/12)) * ((n:ℝ) ^ ((11:ℝ)/12)) :=
          mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg (by positivity) _)
      _ = (e / 3) * (n:ℝ) := by rw [mul_assoc, hsplit]
  rw [neg_mul] at hneg ⊢
  exact le_trans (neg_le_neg_iff.mpr habs) hneg

end OddElim


/-! ### The remaining core: the deep signed bound

The assembly above reduces the frozen floor to the single signed statement below:
the off-diagonal grouped series over the outer target is bounded below by `−εn`.
Per the route analysis this decomposes into three regimes: the explicit negative
even-`j` main term (`o(n)`, unconditional), the small-`j` Mertens/PNT
class-uniformity bound, and the large-`j` oscillation (BandTail) — the latter two
forming the shared deep input with inner-floor. -/

/-- **Even-part band/tail decomposition (interface of the two deep targets).**
The even-`m` signed sum splits at a frequency cutoff `J₀` into the *linear band*
`|m − n| ≤ J₀` — where `sinc_q(j) = 2(H_q − h_q) + O(j²H_q³)` uniformly by
`sinc_linearization`, so the Ramanujan linear-moment identity extracts the main
term — and the *tail* `|m − n| > J₀`, a pure oscillation regime. The reduction is
exact and unconditional for every cutoff `J₀`; each piece is an independent closed
target. This is the formal two-part interface of the shared deep input agreed on
discussion #3806 (band = class-uniformity of the Goldbach masses in residue
classes, tail = character mean-square / BandTail oscillation). Note the
linearization error on the band is itself a Ramanujan-weighted sum against the
smooth weight `j²`, so it falls under the same class-uniformity input as the main
term — the premises below therefore keep the exact `annInt` kernel. -/
lemma even_part_bound_of_parts (n : ℕ) (hn : 2^63 ≤ n) (heven : Even n) {e : ℝ} (he : 0 < e)
    (J₀ : ℕ)
    (hband : -(e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter
        (fun m => m % 2 = 0 ∧ m ≠ n ∧ ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re)
    (htail : -(e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter
        (fun m => m % 2 = 0 ∧ m ≠ n ∧ ¬ ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re) :
    -(2 * e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  classical
  have hunion : (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n)
      = (Finset.range (2 * n + 1)).filter
          (fun m => m % 2 = 0 ∧ m ≠ n ∧ ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀)
        ∪ (Finset.range (2 * n + 1)).filter
          (fun m => m % 2 = 0 ∧ m ≠ n ∧ ¬ ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases h : ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀ <;> tauto
  have hdisj : Disjoint
      ((Finset.range (2 * n + 1)).filter
        (fun m => m % 2 = 0 ∧ m ≠ n ∧ ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀))
      ((Finset.range (2 * n + 1)).filter
        (fun m => m % 2 = 0 ∧ m ≠ n ∧ ¬ ((m:ℤ) - (n:ℤ)).natAbs ≤ J₀)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter] at h1 h2
    tauto
  rw [hunion, Finset.sum_union hdisj]
  linarith

/-- The even-`m` half of the off-diagonal series over `remainder ∖ inner`, rewritten
through `JG` on the target set and its half-shift — the hook for the two-window
kernel-model premise (P2). -/
lemma even_part_via_JG (n : ℕ) (heven : Even n)
    (hB : MeasurableSet (remainderRegion n \ innerRegion n))
    (hsub : remainderRegion n \ innerRegion n ⊆ Set.Icc (0:ℝ) 1) :
    ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re
      = (JG n (remainderRegion n \ innerRegion n)
          + JG n (shiftHalf (remainderRegion n \ innerRegion n))) / 2
        - goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re :=
  JG_even_projection n heven _ hB hsub

/-- **Even-part floor combination.** If both the target band `B = remainder ∖ inner`
and its half-shift `B' = shiftHalf B` admit the diagonal-inclusive model floor
`JG ≥ conv n n·μ(B) − (e/3)·n` (delivered by the P2 proximity plus the BandTail
model floor), then the even-`m` off-diagonal sum is bounded below by `−(2e/3)·n`:
the diagonal `conv n n·μ(B)` appears once in each floor and cancels against the
`− diag` of the even projection. This fixes the interface of the two deep children. -/
lemma even_part_bound_of_floors (n : ℕ) (heven : Even n) {e : ℝ} (he : 0 < e)
    (hbig : 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n)
    (hB : MeasurableSet (remainderRegion n \ innerRegion n))
    (hsub : remainderRegion n \ innerRegion n ⊆ Set.Icc (0:ℝ) 1)
    (hf1 : goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re
        - (e/3) * n ≤ JG n (remainderRegion n \ innerRegion n))
    (hf2 : goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re
        - (e/3) * n ≤ JG n (shiftHalf (remainderRegion n \ innerRegion n))) :
    -(2 * e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  have h1 := even_part_via_JG n heven hB hsub
  have hEN : 0 ≤ (e:ℝ) * n := mul_nonneg he.le (Nat.cast_nonneg n)
  linarith

/-! ### The deep premises: signed model proximity (P2) and the model floor

The even-`m` core reduces to two natural shared inputs, both stated over the
target band `B = remainder ∖ inner` and its half-shift:

1. **P2 (signed model proximity)** `WideAnnulusP2`: the true Goldbach integral
   `JG` over the band is within `(e/6)·n` of the kernel-collapse model
   `wideAnnulusModel` — the medium-band character mean-square estimate pushed to
   `q ≤ n^{1/3}`, or a fixed zero-free strip for Dirichlet `L`-functions. This is
   the same deep input as the inner floor (discussion #3806, PR #3931).
2. **Model floor** `WideAnnulusModelFloor`: the kernel-collapse model dominates
   the diagonal-inclusive floor `G(n)·μ(B) − (e/6)·n`, i.e. the model's
   off-diagonal part over the wide annuli is bounded below. The high window
   `q ≫ Q·n^{1/6}` follows from the BandTail prefix floors (`BandTailExtract`);
   the low window is part of the open core. -/

/-- **Kernel-collapse model sum** over the wide annuli `Q < q ≤ Q₁`: the
Ramanujan-collapsed model `(μ(q)/φ(q))²·c_q(n)·annMassOuter n q` (see
`collapse_sum_csum`) — the model of the grouped signed series over the target
band. -/
noncomputable def wideAnnulusModel (n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc (Qf n) (Q1f n),
    (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2
      * (csum q n).re * annMassOuter n q

/-- **P2: wide-annulus signed model proximity** — the true Goldbach integral over
the target band and over its half-shift is within `(e/6)·n` of the
kernel-collapse model. For even `n` the half-shifted band has the *same* model
value (the half-period twist `e(−n/2) = 1`), so both instances share one model
sum. -/
def WideAnnulusP2 (n : ℕ) (e : ℝ) : Prop :=
  |JG n (remainderRegion n \ innerRegion n) - wideAnnulusModel n| ≤ (e/6) * n
    ∧ |JG n (shiftHalf (remainderRegion n \ innerRegion n)) - wideAnnulusModel n|
        ≤ (e/6) * n

/-- **Wide-annulus model floor**: the kernel-collapse model dominates the
diagonal-inclusive floor `G(n)·μ(B) − (e/6)·n`; equivalently, the model's
off-diagonal part over the wide annuli is bounded below by `−(e/6)·n`. -/
def WideAnnulusModelFloor (n : ℕ) (e : ℝ) : Prop :=
  wideAnnulusModel n
    ≥ goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/6) * n

/-- **Remaining deep core (even-`m` half).** The even-`m` part of the grouped
off-diagonal signed series over `remainder ∖ inner` is bounded below by `−(2e/3)·n`,
given the two deep premises `WideAnnulusP2` and `WideAnnulusModelFloor`. Via
`even_part_bound_of_floors` this is exactly the two floor statements for `B` and
`shiftHalf B` — the cut children. -/
lemma even_part_bound_of_deep (n : ℕ) (hn : 2^63 ≤ n) (heven : Even n) {e : ℝ} (he : 0 < e)
    (hbig : 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n)
    (hP2 : WideAnnulusP2 n e) (hmf : WideAnnulusModelFloor n e) :
    -(2 * e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  classical
  have hB : MeasurableSet (remainderRegion n \ innerRegion n) :=
    (measurableSet_remainderRegion n).diff (measurableSet_innerRegion n)
  have hsub : remainderRegion n \ innerRegion n ⊆ Set.Icc (0:ℝ) 1 :=
    Set.diff_subset.trans (remainderRegion_subset_Icc n hn)
  obtain ⟨hP21, hP22⟩ := hP2
  obtain ⟨hP21l, _⟩ := abs_le.mp hP21
  have hmf' : wideAnnulusModel n
      ≥ goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/6) * n := hmf
  have hf1 : goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re
        - (e/3) * n ≤ JG n (remainderRegion n \ innerRegion n) := by
    linarith
  obtain ⟨hP22l, _⟩ := abs_le.mp hP22
  have hf2 : goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re
        - (e/3) * n ≤ JG n (shiftHalf (remainderRegion n \ innerRegion n)) := by
    linarith
  exact even_part_bound_of_floors n heven he hbig hB hsub hf1 hf2

/-- **Remaining deep core (even-`m` half).** The unconditional form of the even-`m`
bound. By `even_part_bound_of_deep` it follows from the two deep premises
`WideAnnulusP2` (signed model proximity) and `WideAnnulusModelFloor` (model
floor) — this `sorry` is the *only* remaining open input of the file, and it is
exactly the shared medium-band deep input with the inner floor (discussion
#3806, PR #3931). -/
lemma even_part_bound (n : ℕ) (hn : 2^63 ≤ n) (heven : Even n) {e : ℝ} (he : 0 < e)
    (hbig : 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n) :
    -(2 * e / 3) * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  sorry

/-- **Deep signed bound.** The grouped off-diagonal signed series over
`remainder ∖ inner` is bounded below by `−εn` for large even `n`. The odd-`m` half
is elementary — `G(m) = O(log n)` on odd targets while the annulus kernel is
`O(1/(π|j|))`, giving `−(32 log 2/π)·n^{11/12} = o(n)` (proved above) — and is
absorbed into `−e/3·n` at the threshold `N(e) = 2^(60+12·⌈1/e⌉)`. The even-`m` half
carries the remaining budget `−2e/3·n` and is the deep core `even_part_bound`. -/
lemma deep_signed_bound (n : ℕ) (heven : Even n) {e : ℝ} (he : 0 < e)
    (hbig : 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n) :
    -e * n ≤ ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => m ≠ n),
      goldbachConv n m * (annInt ((m:ℤ) - (n:ℤ)) (remainderRegion n \ innerRegion n)).re := by
  classical
  have hnmod2 : n % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
  have h63 : 2 ^ 63 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2)
      (show 63 ≤ 60 + 12 * Nat.ceil (1 / e) from by
        have h1 : 1 ≤ Nat.ceil (1 / e) := Nat.one_le_ceil_iff.mpr (div_pos (by norm_num) he)
        omega)) hbig
  have hunion : (Finset.range (2 * n + 1)).filter (fun m => m ≠ n)
      = (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1)
        ∪ (Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · intro h
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · exact Or.inr ⟨h.1, hm, h.2⟩
      · exact Or.inl ⟨h.1, hm⟩
    · intro h
      rcases h with ⟨hr, h1⟩ | ⟨hr, h1⟩
      · exact ⟨hr, by omega⟩
      · exact ⟨hr, h1.2⟩
  have hdisj : Disjoint ((Finset.range (2 * n + 1)).filter (fun m => m % 2 = 1))
      ((Finset.range (2 * n + 1)).filter (fun m => m % 2 = 0 ∧ m ≠ n)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hodd := odd_part_bound n heven he hbig
  have hev := even_part_bound n h63 heven he hbig
  linarith


theorem WideRemainderOuterFloor : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n \ inner n) := by
  show ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n:ℝ)) ≤ JG n (remainderRegion n \ innerRegion n)
  intro e hε
  refine ⟨2 ^ (60 + 12 * Nat.ceil (1 / e)), fun n hn heven => ?_⟩
  rw [← neg_mul]
  apply floor_of_offdiag n (measurableSet_outerTarget n) hε
  rw [offdiag_sum_grouped]
  exact deep_signed_bound n heven hε hn

/-! ### The high-window model floor

The kernel-collapse model `wideAnnulusModel` splits at a cutoff `A` into a low
window `Q < q ≤ A` (the open core of the model floor) and a high window
`A < q ≤ Q₁`.  For the high window the BandTail prefix floors
(`BandTail.uniform_prefix_floor`, proved unconditionally in `BandTailExtract`)
give a one-sided Abel bound: the main term `∑ F n q · (M(H_q)/q)` is bounded
below by `−(e/100)·n` by summation by parts against the decreasing weight
`M(H_q)/q`, and the inner-radius remainder `∑ F n q · (M(h_q)/q)` has absolute
value at most `(e/100)·n` by the totient tail bound.  Hence the high-window
tail of the model is bounded below by `−(e/50)·n`. -/

section HighWindow

open scoped ComplexConjugate

/-- The Ramanujan-collapsed model coefficient `(μ(q)/φ(q))²·c_q(n)` — the
coefficient of the outer-annulus mass in `wideAnnulusModel`. -/
noncomputable def modelCoeff (n q : ℕ) : ℝ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * (csum q n).re

/-- `wideAnnulusModel` groups the model coefficients against the outer-annulus
masses. -/
lemma wideAnnulusModel_eq (n : ℕ) : wideAnnulusModel n
    = ∑ q ∈ Finset.Ioc (Qf n) (Q1f n), modelCoeff n q * annMassOuter n q := rfl

/-- The kernel mass is nonnegative for nonnegative radius. -/
lemma annKernelMass_nonneg (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ GoldbachExplicitModeledMajor.kernelMass n b := by
  have h0 : GoldbachExplicitModeledMajor.kernelMass n 0 = 0 := by
    unfold GoldbachExplicitModeledMajor.kernelMass
    rw [neg_zero, intervalIntegral.integral_same]
  have h1 := GoldbachExplicitModeledMajor.kernelMass_mono (by norm_num : (0:ℝ) ≤ 0) hb n
  rw [h0] at h1
  exact h1

/-- `c_q(1) = μ(q)`. -/
lemma csum_one_eq_moebius (q : ℕ) (hq : 0 < q) :
    csum q 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  by_cases hsq : Squarefree q
  · exact csum_of_coprime q 1 hq hsq (Nat.coprime_one_left q)
  · rw [csum_eq_intCast q 1 hq, Nat.gcd_one_right q]
    simp

/-- The canonical injection of `ℕ` into `ℂ` is the real embedding. -/
lemma natCast_complex_eq (n : ℕ) : ((n : ℕ) : ℂ) = Complex.ofReal ((n : ℕ) : ℝ) := rfl

/-- The high-window Ramanujan sum is the conjugate of `csum` — the phase
conventions agree up to conjugation. -/
lemma HiWin_ram_eq_conj_csum (q n : ℕ) : HiWin.ram q n = conj (csum q n) := by
  have hterm : ∀ a : ℕ, HiWin.phase ((n:ℝ) * a / q) = conj (GE (-(n:ℝ) * a / q)) := by
    intro a
    have hpe : HiWin.phase ((n:ℝ) * a / q) = GE ((n:ℝ) * a / q) := rfl
    rw [hpe, conj_GE]
    congr 1
    ring
  unfold HiWin.ram csum
  rw [map_sum (starRingEnd ℂ)]
  exact Finset.sum_congr rfl fun a _ => hterm a

/-- Conjugating the high-window Ramanujan sum recovers `csum`. -/
lemma conj_HiWin_ram_eq_csum (q n : ℕ) : conj (HiWin.ram q n) = csum q n := by
  have hterm : ∀ a : ℕ, conj (HiWin.phase ((n:ℝ) * a / q)) = GE (-(n:ℝ) * a / q) := by
    intro a
    have hpe : HiWin.phase ((n:ℝ) * a / q) = GE ((n:ℝ) * a / q) := rfl
    rw [hpe, conj_GE]
    congr 1
    ring
  unfold HiWin.ram csum
  rw [map_sum (starRingEnd ℂ)]
  exact Finset.sum_congr rfl fun a _ => hterm a

/-- The BandTail connection: `HiWin.F n q = q·modelCoeff n q`. -/
lemma HiWin_F_eq_modelCoeff (n q : ℕ) (hq : 0 < q) :
    HiWin.F n q = (q:ℝ) * modelCoeff n q := by
  have hF : HiWin.F n q = (q:ℝ) * (HiWin.coefficient q n).re := by
    simp [HiWin.F]
  rw [hF]
  have hram1 : HiWin.ram q 1 = (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
    rw [HiWin_ram_eq_conj_csum, csum_one_eq_moebius q hq, starRingEnd_apply, star_intCast]
    simp
  have hcoef : (HiWin.coefficient q n).re = modelCoeff n q := by
    have hreal : csum q n = (((csum q n).re : ℝ) : ℂ) := by
      have h := Complex.re_add_im (csum q n)
      simp only [csum_im_eq_zero q n hq, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.symm
    unfold HiWin.coefficient modelCoeff
    rw [natCast_complex_eq, hram1, conj_HiWin_ram_eq_csum, hreal, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  rw [hcoef]

/-- For `g ∣ q` with `q` squarefree, `φ(g) ≤ φ(q)`. -/
lemma totient_le_totient_of_dvd_of_squarefree {g q : ℕ} (hq0 : 0 < q) (hsq : Squarefree q)
    (hdvd : g ∣ q) : Nat.totient g ≤ Nat.totient q := by
  have hdvd' := hdvd
  obtain ⟨m, hm⟩ := hdvd'
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hdvd hq0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      rw [Nat.mul_zero] at hm
      omega
    · exact h
  have hcop : Nat.Coprime g m :=
    Nat.coprime_of_squarefree_mul (by rw [← hm]; exact hsq)
  rw [hm, Nat.totient_mul hcop]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.totient_pos.mpr hm0)

/-- The model coefficient is bounded by the reciprocal totient. -/
lemma abs_modelCoeff_le_inv_totient (n q : ℕ) (hq : 0 < q) :
    |modelCoeff n q| ≤ 1 / (Nat.totient q : ℝ) := by
  have hφ0 : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases hsf : Squarefree q
  · have hμsq : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
      have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      exact_mod_cast this
    have hab := abs_csum_re_le_totient_gcd q n hq hsf
    have hmono := totient_le_totient_of_dvd_of_squarefree hq hsf (Nat.gcd_dvd_left q n)
    have hge : (0:ℝ) ≤ 1 / (Nat.totient q : ℝ) ^ 2 := by positivity
    have h0 : modelCoeff n q
        = (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2
            * (csum q n).re := rfl
    calc |modelCoeff n q|
        = |(((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2|
            * |(csum q n).re| := by rw [h0, abs_mul]
      _ = 1 / (Nat.totient q : ℝ) ^ 2 * |(csum q n).re| := by
          rw [div_pow, hμsq,
            abs_of_pos (div_pos (by norm_num) (pow_pos (by exact_mod_cast hφ0) 2))]
      _ ≤ 1 / (Nat.totient q : ℝ) ^ 2 * (Nat.totient (Nat.gcd q n) : ℝ) :=
          mul_le_mul_of_nonneg_left hab hge
      _ ≤ 1 / (Nat.totient q : ℝ) ^ 2 * (Nat.totient q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hmono) hge
      _ = 1 / (Nat.totient q : ℝ) := by field_simp
  · have hμ0 : (ArithmeticFunction.moebius q : ℤ) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
    have hmc : modelCoeff n q = 0 := by
      unfold modelCoeff
      rw [hμ0]; simp
    rw [hmc, abs_zero]
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

/-- `(2:ℝ) ≤ n^(1/3)` for `n ≥ 2^63`. -/
lemma rpow_third_ge_two (n : ℕ) (hn : 2^63 ≤ n) : (2:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
  have h2 : ((2:ℝ)^63)^(1/3:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have h21 : ((2:ℝ)^63)^(1/3:ℝ) = (2:ℝ)^21 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ (2:ℝ))]
    norm_num
  rw [h21] at h2
  norm_num at h2
  exact le_trans (by norm_num) h2

lemma Q1f_ge_half_rpow (n : ℕ) (hn : 2^63 ≤ n) :
    (n:ℝ)^(1/3:ℝ) / 2 ≤ (Q1f n : ℝ) := by
  have hx2 := rpow_third_ge_two n hn
  unfold Q1f
  by_contra hcon
  have hlt : (Nat.floor ((n:ℝ)^(1/3:ℝ)) : ℝ) < (n:ℝ)^(1/3:ℝ) / 2 := not_le.mp hcon
  have hfl : (n:ℝ)^(1/3:ℝ) < (Nat.floor ((n:ℝ)^(1/3:ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

lemma Q1f_pos (n : ℕ) (hn : 2^63 ≤ n) : 0 < Q1f n := by
  have hx1 : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := le_trans (by norm_num) (rpow_third_ge_two n hn)
  unfold Q1f
  exact Nat.floor_pos.mpr hx1

/-- Outer-annulus mass decay: the annulus mass `M(H_q) − M(h_q)` is at most
`q·n^{5/6}/(2Q)`, from the sinc tail `∫_r^∞ (sin u/u)² ≤ 1/(2r)` at `r = Q·n^{1/6}/(qn)`. -/
lemma annMassOuter_le_decay (n q : ℕ) (hn : 2^63 ≤ n) (hq : 0 < q) :
    annMassOuter n q ≤ (q:ℝ) * (n:ℝ)^(5/6:ℝ) / (2 * Qf n) := by
  have hn0 : (0:ℕ) < n := by omega
  have hn1 : (1:ℕ) ≤ n := Nat.succ_le_of_lt hn0
  have hn0r : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  have hn1r : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hQ0 : (0:ℝ) < Qf n := by exact_mod_cast (Qf_pos n)
  have h60 : (n:ℝ)^(1/6:ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn0r _)
  have hr0 : (0:ℝ) < (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)) :=
    div_pos (mul_pos hQ0 (Real.rpow_pos_of_pos hn0r _)) (mul_pos hq0 hn0r)
  have hR0 : (0:ℝ) < (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by
    have hH0 : 0 < Hf n := by
      unfold Hf
      exact mul_pos (mul_pos (by norm_num : (0:ℕ) < 256) (Q1f_pos n hn)) (Qf_pos n)
    exact div_pos (by exact_mod_cast hH0) (mul_pos hq0 hn0r)
  have hr_le : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))
      ≤ (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) := by
    have hqn : (0:ℝ) ≤ (q:ℝ)*(n:ℝ) := le_of_lt (mul_pos hq0 hn0r)
    have hnum : (Qf n:ℝ)*(n:ℝ)^(1/6:ℝ) ≤ (Hf n:ℝ) := by
      have hH : (Hf n:ℝ) = (Qf n:ℝ)*(256*(Q1f n:ℝ)) := by
        have h6 : (Hf n : ℕ) = 256 * (Q1f n * Qf n : ℕ) := by
          unfold Hf; ring
        rw [h6]; push_cast; ring
      rw [hH]
      have h2 : (n:ℝ)^(1/6:ℝ) ≤ 256*(Q1f n:ℝ) := by
        have h3 : (n:ℝ)^(1/6:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1r (by norm_num : (1/6:ℝ) ≤ (1/3:ℝ))
        have h4 : (n:ℝ)^(1/3:ℝ) ≤ 2*(Q1f n:ℝ) := by
          have h5 := Q1f_ge_half_rpow n hn
          linarith
        linarith
      exact mul_le_mul_of_nonneg_left h2 hQ0.le
    exact div_le_div_of_nonneg_right hnum hqn
  have hk2 : (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 1/2 := by
    have hHn : (Hf n:ℝ) < (n:ℝ)/2 := Hf_lt_half n hn
    have h1 : (Hf n:ℝ)/((q:ℝ)*(n:ℝ)) ≤ ((n:ℝ)/2)/((q:ℝ)*(n:ℝ)) :=
      div_le_div_of_nonneg_right hHn.le (le_of_lt (mul_pos hq0 hn0r))
    have h2 : ((n:ℝ)/2)/((q:ℝ)*(n:ℝ)) = 1/((2:ℝ)*q) := by
      field_simp [hn0r.ne', hq0.ne']
    have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    have h3 : (1:ℝ)/((2:ℝ)*q) ≤ 1/2 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hq0) (by norm_num)]
      linarith
    linarith [h1, h3]
  have hdecay := kernelMass_le_decay n _ _ hr0 hr_le hk2
  have hsplit : annMassOuter n q
      = GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
        - GoldbachExplicitModeledMajor.kernelMass n
            ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) := rfl
  rw [hsplit]
  have h50 : (n:ℝ)^(5/6:ℝ) = (n:ℝ)/(n:ℝ)^(1/6:ℝ) := by
    have h51 : (5/6:ℝ) = (1:ℝ) - (1/6:ℝ) := by norm_num
    rw [h51, Real.rpow_sub hn0r, Real.rpow_one]
  have h2 : 1/(2*((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))))
      = (q:ℝ)*(n:ℝ)^(5/6:ℝ)/(2*Qf n) := by
    rw [h50]
    field_simp [hq0.ne', hn0r.ne', h60, hQ0.ne']
  linarith [hdecay, h2]

/-- Sharper model-coefficient bound via the Ramanujan sum:
`|modelCoeff n q| ≤ φ((q,n))/φ(q)²`, refining `abs_modelCoeff_le_inv_totient`. -/
lemma modelCoeff_abs_le (n q : ℕ) (hq : 0 < q) :
    |modelCoeff n q| ≤ (Nat.totient (Nat.gcd q n) : ℝ) / (Nat.totient q : ℝ)^2 := by
  have hφ0 : (0:ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases hsq : Squarefree q
  · have hμ1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ)^2 = 1 := by
      have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      exact_mod_cast h
    have hab := abs_csum_re_le_totient_gcd q n hq hsq
    have hge : (0:ℝ) ≤ 1 / (Nat.totient q : ℝ)^2 := by positivity
    have h0 : modelCoeff n q
        = (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ))^2
          * (csum q n).re := rfl
    calc |modelCoeff n q|
        = |(((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ))^2|
            * |(csum q n).re| := by rw [h0, abs_mul]
      _ = 1 / (Nat.totient q : ℝ)^2 * |(csum q n).re| := by
          rw [div_pow, hμ1,
            abs_of_pos (div_pos (by norm_num : (0:ℝ) < 1) (pow_pos hφ0 2))]
      _ ≤ 1 / (Nat.totient q : ℝ)^2 * (Nat.totient (Nat.gcd q n) : ℝ) :=
          mul_le_mul_of_nonneg_left hab hge
      _ = (Nat.totient (Nat.gcd q n) : ℝ) / (Nat.totient q : ℝ)^2 := by ring
  · have hμ0 : (ArithmeticFunction.moebius q : ℤ) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    have hmc : modelCoeff n q = 0 := by
      unfold modelCoeff
      rw [hμ0]; simp
    rw [hmc, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-! ### 高窗计数恒等式：`∑_{d ∣ m, squarefree} 1/φ(d) = m/φ(m)` -/

/-- Sum–product expansion over the powerset of a finite set of primes:
`∑_{t ⊆ s} ∏_{p ∈ t} f p = ∏_{p ∈ s} (1 + f p)`. -/
theorem powerset_sum_prod (f : ℕ → ℚ) (s : Finset ℕ) :
    ∑ t ∈ s.powerset, ∏ p ∈ t, f p = ∏ p ∈ s, (1 + f p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hps : (insert a s).powerset = s.powerset ∪ Finset.image (fun t => insert a t) s.powerset := by
      apply Finset.ext
      intro t
      constructor
      · intro ht
        have htp : t ⊆ insert a s := Finset.mem_powerset.mp ht
        rw [Finset.mem_union, Finset.mem_image]
        by_cases hain : a ∈ t
        · right
          refine ⟨t.erase a, ?_, ?_⟩
          · rw [Finset.mem_powerset]
            intro p hp
            have h1 : p ≠ a ∧ p ∈ t := Finset.mem_erase.mp hp
            rcases Finset.mem_insert.mp (htp h1.2) with h2 | h2
            · exact absurd h2 h1.1
            · exact h2
          · rw [Finset.insert_erase hain]
        · left
          rw [Finset.mem_powerset]
          intro p hp
          rcases Finset.mem_insert.mp (htp hp) with h2 | h2
          · exact absurd (h2 ▸ hp) hain
          · exact h2
      · intro ht
        rw [Finset.mem_union, Finset.mem_image] at ht
        rcases ht with h | ⟨u, hu, heq⟩
        · rw [Finset.mem_powerset]
          exact (Finset.mem_powerset.mp h).trans (Finset.subset_insert a s)
        · rw [← heq]
          rw [Finset.mem_powerset]
          intro p hp
          rcases Finset.mem_insert.mp hp with h2 | h2
          · exact h2 ▸ Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem (Finset.mem_powerset.mp hu h2)
    have hinj : ∀ x ∈ s.powerset, ∀ y ∈ s.powerset,
        (fun t => insert a t) x = (fun t => insert a t) y → x = y := by
      intro x hx y hy hxy
      apply Finset.ext
      intro p
      rw [Finset.mem_powerset] at hx hy
      have hxy'' := Finset.ext_iff.mp hxy p
      simp only [Finset.mem_insert] at hxy''
      have hxy' : p ∈ insert a x ↔ p ∈ insert a y := by
        constructor
        · intro hp
          rcases hxy''.mp (Finset.mem_insert.mp hp) with h | h
          · exact h ▸ Finset.mem_insert_self a y
          · exact Finset.mem_insert_of_mem h
        · intro hp
          rcases hxy''.mpr (Finset.mem_insert.mp hp) with h | h
          · exact h ▸ Finset.mem_insert_self a x
          · exact Finset.mem_insert_of_mem h
      constructor
      · intro hp
        have hix : p ∈ insert a x := Finset.mem_insert_of_mem hp
        rcases Finset.mem_insert.mp (hxy'.mp hix) with h | h
        · exfalso
          apply ha
          have hax : a ∈ x := h ▸ hp
          exact hx hax
        · exact h
      · intro hp
        have hiy : p ∈ insert a y := Finset.mem_insert_of_mem hp
        rcases Finset.mem_insert.mp (hxy'.mpr hiy) with h | h
        · exfalso
          apply ha
          have hay : a ∈ y := h ▸ hp
          exact hy hay
        · exact h
    have hdisj : Disjoint s.powerset (Finset.image (fun t => insert a t) s.powerset) := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hcon
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hy
      have hy' : a ∈ insert a u := Finset.mem_insert_self _ _
      have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      exact hx' (by rw [hcon, ← heq]; exact hy')
    have h1 : ∀ t ∈ s.powerset, (∏ p ∈ insert a t, f p) = f a * ∏ p ∈ t, f p := by
      intro t ht
      exact Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp ht h))
    rw [hps, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.prod_insert ha, ← ih,
      Finset.sum_congr rfl (fun t ht => h1 t ht), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring

/-- Pointwise reciprocal of a finite product is the product of reciprocals. -/
theorem prod_inv_eq (s : Finset ℕ) (g : ℕ → ℚ) :
    (∏ p ∈ s, g p)⁻¹ = ∏ p ∈ s, (g p)⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_inv, ih, Finset.prod_insert ha]

/-- Totient of a product of distinct primes, in `ℚ`. -/
theorem totient_prod_of_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    ((Nat.totient (∏ p ∈ t, p) : ℕ) : ℚ) = ∏ p ∈ t, ((p - 1 : ℕ) : ℚ) := by
  classical
  induction t using Finset.induction with
  | empty => simp [Nat.totient_one]
  | insert a t ha ih =>
    have hap : a.Prime := ht a (Finset.mem_insert_self _ _)
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ t, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hpp : p.Prime := ht' p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime hap).mp (Nat.gcd_dvd_left a p) with h | h
      · exact h
      · exfalso
        have hdp : a ∣ p := h ▸ Nat.gcd_dvd_right a p
        rcases (Nat.dvd_prime hpp).mp hdp with h' | h'
        · exact hap.ne_one h'
        · exact hne h'
    rw [Finset.prod_insert ha, Nat.totient_mul hcop]
    push_cast [ih ht']
    rw [Finset.prod_insert ha, Nat.totient_prime hap]

/-- `m/φ(m) = ∏_{p ∣ m} p/(p−1)`. -/
theorem m_div_totient_eq_prod (m : ℕ) (hm : m ≠ 0) :
    ((m:ℚ) / (Nat.totient m : ℕ)) = ∏ p ∈ Nat.primeFactors m, ((p:ℚ) / (p - 1)) := by
  have hmQ : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  have h := Nat.totient_eq_mul_prod_factors m
  rw [h, div_eq_inv_mul, mul_inv, mul_comm (m:ℚ)⁻¹, mul_assoc,
    inv_mul_cancel₀ hmQ, mul_one, prod_inv_eq]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hp1 : ((p:ℚ) - 1) ≠ 0 := by
    have h2 : (2:ℚ) ≤ p := by exact_mod_cast hpp.two_le
    linarith
  have hkey : ((1:ℚ) - (p:ℚ)⁻¹) = ((p:ℚ) - 1)/p := by
    rw [eq_comm, div_eq_iff hp0, sub_mul, inv_mul_cancel₀ hp0]
    ring
  rw [hkey, inv_div]

/-- **Squarefree-divisor identity.**  `∑_{d ∣ m, squarefree} 1/φ(d) = m/φ(m)`:
expand over the powerset of the prime factors and use the sum–product formula. -/
theorem sum_inv_totient_eq (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors with Squarefree d, (1:ℚ)/(Nat.totient d)) = (m:ℚ)/(Nat.totient m) := by
  rw [Nat.sum_divisors_filter_squarefree hm]
  have hbridge : (UniqueFactorizationMonoid.normalizedFactors m).toFinset = Nat.primeFactors m := by
    rw [Nat.factors_eq m]
    rfl
  rw [hbridge]
  have hterm : ∀ i ∈ (Nat.primeFactors m).powerset,
      ((1:ℚ)/(Nat.totient i.val.prod)) = ∏ p ∈ i, ((1:ℚ)/((p:ℚ) - 1)) := by
    intro i hi
    have hprimes : ∀ p ∈ i, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hi) hp)
    have hphi := totient_prod_of_primes i hprimes
    have hprod : (∏ p ∈ i, p) = i.val.prod := by
      rw [Finset.prod_eq_multiset_prod]
      show (i.val.map id).prod = i.val.prod
      rw [Multiset.map_id]
    rw [← hprod, hphi, ← inv_eq_one_div, prod_inv_eq]
    apply Finset.prod_congr rfl
    intro p hp
    rw [inv_eq_one_div, Nat.cast_sub (hprimes p hp).one_le]
    simp
  rw [Finset.sum_congr rfl (fun i hi => hterm i hi), powerset_sum_prod,
    m_div_totient_eq_prod m hm]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : ((p:ℚ) - 1) ≠ 0 := by
    have h2 : (2:ℚ) ≤ p := by exact_mod_cast hpp.two_le
    linarith
  have hmul : ((1:ℚ) + 1/((p:ℚ) - 1)) * ((p:ℚ) - 1) = (p:ℚ) := by
    have h2 : ((1:ℚ)/((p:ℚ) - 1)) * ((p:ℚ) - 1) = 1 := by
      rw [← inv_eq_one_div, inv_mul_cancel₀ hp1]
    calc ((1:ℚ) + 1/((p:ℚ) - 1)) * ((p:ℚ) - 1)
        = ((p:ℚ) - 1) + ((1:ℚ)/((p:ℚ) - 1)) * ((p:ℚ) - 1) := by ring
      _ = ((p:ℚ) - 1) + 1 := by rw [h2]
      _ = (p:ℚ) := by ring
  rw [eq_comm, div_eq_iff hp1, hmul]

/-- **High-window model floor.**  The tail of the kernel-collapse model over the
high moduli `A < q ≤ Q₁` is bounded below by `−(e/50)·n` for a cutoff `A` above
the low window `Q < q ≤ A`.  The low window itself is the open core of the model
floor (see `WideAnnulusModelFloor`).

Proof sketch: split `annMassOuter n q = M(H_q) − M(h_q)` and write
`modelCoeff n q = HiWin.F n q / q`.  The main term `∑ HiWin.F n q · (M(H_q)/q)`
is bounded below by `−(e/100)·n` via `HiWin.weighted_prefix_lower` — Abel
summation against the decreasing weight `M(H_q)/q`, using the unconditional
BandTail prefix floors `HiWin.uniform_prefix_floor` with `δ = e/200` — while the
inner-radius remainder has absolute value at most `(e/100)·n` by
`kernelMass_le_length` and the totient tail bound `HiWin.totient_tail`, taking
`A ≥ 6400·Q·n^{1/6}/e`. -/
theorem high_window_model_floor (n : ℕ) (hn : 2^63 ≤ n) {e : ℝ} (he : 0 < e) :
    ∃ A : ℕ, Qf n < A ∧
      -(e/50)*n ≤ ∑ q ∈ Finset.Ioc A (Q1f n), modelCoeff n q * annMassOuter n q := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have hn1 : 1 ≤ n := le_trans (by norm_num : (1:ℕ) ≤ 2^63) hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hQ1 : 1 ≤ Qf n := by
    unfold Qf
    have h1 : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num : 1 < 2) (by linarith : 2 ≤ n + 2)
    have h2 : 1 ≤ Nat.log 2 (n + 2) := Nat.succ_le_of_lt h1
    rw [Nat.pow_two]
    exact Nat.mul_le_mul h2 h2
  have hQR : (1:ℝ) ≤ Qf n := by exact_mod_cast hQ1
  -- the unconditional BandTail prefix floors
  obtain ⟨A₀, hA₀⟩ := HiWin.uniform_prefix_floor (R := Q1f n + 1) (by norm_num)
      ((e:ℝ)/200) (div_pos he (by norm_num))
  set x := (6400:ℝ) * (Qf n:ℝ) * (n:ℝ)^(1/6:ℝ) / e with hx
  set A := max (max A₀ (Nat.ceil x + 1)) (Qf n + 1) with hA
  have hA₀le : A₀ ≤ A := le_trans (Nat.le_max_left A₀ (Nat.ceil x + 1)) (Nat.le_max_left _ _)
  have hQple : Qf n + 1 ≤ A := Nat.le_max_right _ _
  have hAth : Nat.ceil x + 1 ≤ A := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hA1 : 1 ≤ A := le_trans (by norm_num) hQple
  have hAQ : Qf n < A := lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_refl _)) hQple
  have hAthR : x ≤ (A:ℝ) := by
    have h2 : ((Nat.ceil x : ℕ) : ℝ) + 1 ≤ A := by exact_mod_cast hAth
    linarith [Nat.le_ceil x]
  refine ⟨A, hAQ, ?_⟩
  by_cases hAB : A ≤ Q1f n
  · -- prefix floors for `HiWin.F n` over the window
    have hprefix : ∀ i : ℕ, A ≤ i → i ≤ Q1f n →
        -((e:ℝ)/200*A) ≤ ∑ q ∈ Finset.Ioc A i, HiWin.F n q := by
      intro i hiA hiB
      refine hA₀ A hA₀le n i hiA ?_
      have h1 : Q1f n ≤ Q1f n * A := Nat.le_mul_of_pos_right _ (by exact_mod_cast hA1)
      have h2 : Q1f n * A ≤ (Q1f n + 1) * A := by
        have h3 : (Q1f n + 1) * A = Q1f n * A + A := by ring
        omega
      exact le_trans hiB (le_trans h1 h2)
    -- the decreasing weight `M(H_q)/q`
    set w : ℕ → ℝ := fun q => GoldbachExplicitModeledMajor.kernelMass n
        ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))) / q with hwdef
    have hwnonneg : ∀ i : ℕ, A ≤ i → 0 ≤ w i := by
      intro i _
      exact div_nonneg (annKernelMass_nonneg n (by positivity)) (Nat.cast_nonneg i)
    have hwmono : ∀ i : ℕ, A ≤ i → w (i+1) ≤ w i := by
      intro i hi
      have hi1 : 1 ≤ i := hA1.trans hi
      have hi0 : (0:ℝ) < i := by exact_mod_cast hi1
      simp only [hwdef]
      push_cast
      have hHle : (Hf n:ℝ)/(((i:ℝ)+1)*(n:ℝ)) ≤ (Hf n:ℝ)/((i:ℝ)*(n:ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos (by positivity) hn0) (mul_pos hi0 hn0)]
        have hin : (i:ℝ)*(n:ℝ) ≤ ((i:ℝ)+1)*(n:ℝ) := by
          have hexp : ((i:ℝ)+1)*(n:ℝ) = (i:ℝ)*(n:ℝ) + n := by ring
          linarith [hn0.le]
        calc (Hf n:ℝ) * ((i:ℝ)*(n:ℝ)) ≤ (Hf n:ℝ) * (((i:ℝ)+1)*(n:ℝ)) :=
              mul_le_mul_of_nonneg_left hin (by positivity)
          _ = (Hf n:ℝ) * (((i:ℝ)+1)*(n:ℝ)) := rfl
      have hMmono := GoldbachExplicitModeledMajor.kernelMass_mono (by positivity) hHle n
      have h1 : GoldbachExplicitModeledMajor.kernelMass n
            ((Hf n:ℝ)/(((i:ℝ)+1)*(n:ℝ))) / ((i:ℝ)+1)
          ≤ GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((i:ℝ)*(n:ℝ))) / ((i:ℝ)+1) :=
        div_le_div_of_nonneg_right hMmono (by positivity)
      have h2 : GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((i:ℝ)*(n:ℝ))) / ((i:ℝ)+1)
          ≤ GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((i:ℝ)*(n:ℝ))) / (i:ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hi0]
        have ha := annKernelMass_nonneg n (by positivity :
          (0:ℝ) ≤ (Hf n:ℝ)/((i:ℝ)*(n:ℝ)))
        have hexp : (GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((i:ℝ)*(n:ℝ))))
              * ((i:ℝ)+1)
            = GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((i:ℝ)*(n:ℝ)))
                + GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((i:ℝ)*(n:ℝ))) * (i:ℝ) := by
          ring
        linarith [ha, hexp]
      linarith
    -- main term via Abel summation
    have hmain := HiWin.weighted_prefix_lower A (Q1f n) (fun q => HiWin.F n q) w
      ((e:ℝ)/200*A) hAB (mul_nonneg (div_pos he (by norm_num)).le (Nat.cast_nonneg A))
      hwnonneg hwmono (fun i hiA hiB => hprefix i hiA hiB)
    have hmain' : -((e:ℝ)/200*A*w A) ≤ ∑ q ∈ Finset.Ioc A (Q1f n), HiWin.F n q * w q :=
      hmain
    have hmain'' : -((e:ℝ)/100*n) ≤ ∑ q ∈ Finset.Ioc A (Q1f n), HiWin.F n q * w q := by
      have hMHA := kernelMass_le_card n ((Hf n:ℝ)/((A:ℝ)*(n:ℝ))) (by positivity)
        (Hf_div_qn_le_half n A hn (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hA1))
      have hAR : (A:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hA1)
      have hwA : (e:ℝ)/200*A*w A
          = (e:ℝ)/200 * GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((A:ℝ)*(n:ℝ))) := by
        simp only [hwdef]; field_simp
      have h1 : (e:ℝ)/200*A*w A ≤ (e:ℝ)/100*n := by
        rw [hwA]
        have h21 : (e:ℝ)/200*((n:ℝ)+1) ≤ (e:ℝ)/200*(2*n) := by
          apply mul_le_mul_of_nonneg_left _ (div_pos he (by norm_num)).le
          linarith [hnR]
        have h22 : (e:ℝ)/200*(2*n) = (e:ℝ)/100*n := by ring
        calc (e:ℝ)/200 * GoldbachExplicitModeledMajor.kernelMass n ((Hf n:ℝ)/((A:ℝ)*(n:ℝ)))
            ≤ (e:ℝ)/200*((n:ℝ)+1) := mul_le_mul_of_nonneg_left hMHA (div_pos he (by norm_num)).le
          _ ≤ (e:ℝ)/100*n := by linarith [h21, h22]
      linarith [hmain', h1]
    -- the inner-radius remainder, bounded absolutely via the totient tail
    have hhside : |∑ q ∈ Finset.Ioc A (Q1f n), HiWin.F n q *
        (GoldbachExplicitModeledMajor.kernelMass n
          ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)|
        ≤ (e:ℝ)/100*n := by
      have hC : (0:ℝ) ≤ 2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n := by positivity
      have hstep : ∀ q : ℕ, q ∈ Finset.Ioc A (Q1f n) →
          |HiWin.F n q * (GoldbachExplicitModeledMajor.kernelMass n
              ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)|
          ≤ (2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n) * (1/((q:ℝ)*q.totient)) := by
        intro q hq
        have hAq : A < q := (Finset.mem_Ioc.mp hq).1
        have hq1 : 1 < q := Nat.lt_of_le_of_lt hA1 hAq
        have hq' : 0 < q := Nat.lt_trans (Nat.zero_lt_one) hq1
        have hq0 : (0:ℝ) < q := by exact_mod_cast hq'
        have hφ0 : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq'
        have hM0 : 0 ≤ GoldbachExplicitModeledMajor.kernelMass n
            ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) :=
          annKernelMass_nonneg n (annInner_nonneg n q hn hq')
        calc |HiWin.F n q * (GoldbachExplicitModeledMajor.kernelMass n
              ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)|
            = |HiWin.F n q| * (GoldbachExplicitModeledMajor.kernelMass n
              ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q) := by
              rw [abs_mul, abs_of_nonneg (div_nonneg hM0 (Nat.cast_nonneg q))]
          _ ≤ ((q:ℝ)/(q.totient:ℝ)) * (GoldbachExplicitModeledMajor.kernelMass n
              ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q) := by
              have h3 := abs_modelCoeff_le_inv_totient n q hq'
              have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hq0)
              rw [HiWin_F_eq_modelCoeff n q hq', abs_mul, abs_of_pos (Nat.cast_pos.mpr hq')]
              have h5 := mul_le_mul_of_nonneg_right h4
                (div_nonneg hM0 (Nat.cast_nonneg q))
              have h6 : (q:ℝ) * (1/(q.totient:ℝ)) * (GoldbachExplicitModeledMajor.kernelMass n
                  ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)
                  = ((q:ℝ)/(q.totient:ℝ)) * (GoldbachExplicitModeledMajor.kernelMass n
                  ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q) := by
                field_simp
              exact h5.trans h6.le
          _ ≤ ((q:ℝ)/(q.totient:ℝ)) *
              (2*((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ)))*((n:ℝ)+1)^2/q) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (kernelMass_le_length n _ (annInner_nonneg n q hn hq')) (Nat.cast_nonneg q))
                (div_nonneg (Nat.cast_nonneg q) (le_of_lt hφ0))
          _ = (2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n) * (1/((q:ℝ)*q.totient)) := by
              field_simp
      have htail : ∑ q ∈ Finset.Ioc A (Q1f n), 1/((q:ℝ)*q.totient) ≤ 8/A := by
        have h3 := HiWin.totient_tail A 1 (Q1f n) (by norm_num)
        rw [Nat.cast_one, mul_one] at h3
        have h1 : ∑ q ∈ Finset.Icc 1 (Q1f n), (if A < 1*q then 1/((q:ℝ)*q.totient) else 0)
            = ∑ q ∈ Finset.Ioc A (Q1f n), 1/((q:ℝ)*q.totient) := by
          rw [← Finset.sum_filter]
          have hfilter : (Finset.Icc 1 (Q1f n)).filter (fun q : ℕ => A < 1*q)
              = Finset.Ioc A (Q1f n) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, one_mul]
            omega
          rw [hfilter]
        rw [h1] at h3
        have hApos : (0:ℝ) < (A:ℝ) := by
          have hAn : (0:ℕ) < A := by omega
          exact_mod_cast hAn
        exact (le_div_iff₀ hApos).mpr (by rw [mul_comm]; exact h3)
      calc |∑ q ∈ Finset.Ioc A (Q1f n), HiWin.F n q *
              (GoldbachExplicitModeledMajor.kernelMass n
                ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)|
          ≤ ∑ q ∈ Finset.Ioc A (Q1f n), |HiWin.F n q *
              (GoldbachExplicitModeledMajor.kernelMass n
                ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ Finset.Ioc A (Q1f n),
              (2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n) * (1/((q:ℝ)*q.totient)) :=
            Finset.sum_le_sum (fun q hq => hstep q hq)
        _ = (2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n) *
              ∑ q ∈ Finset.Ioc A (Q1f n), 1/((q:ℝ)*q.totient) := by
            rw [Finset.mul_sum]
        _ ≤ (2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n) * (8/A) :=
            mul_le_mul_of_nonneg_left htail hC
        _ ≤ (e:ℝ)/100*n := by
            have hT : (0:ℝ) < (6400:ℝ)*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/e :=
              div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 6400)
                (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hQR))
                (Real.rpow_pos_of_pos hn0 _)) he
            have hA8 : (8:ℝ)/A ≤ (8:ℝ)/((6400:ℝ)*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/e) :=
              (div_le_div_iff₀ (by exact_mod_cast hA1) hT).mpr
                (mul_le_mul_of_nonneg_left hAthR (by norm_num))
            have hne : (2*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)*((n:ℝ)+1)^2/n) *
                ((8:ℝ)/((6400:ℝ)*(Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/e))
                = (e:ℝ)*((n:ℝ)+1)^2/(400*n) := by
              field_simp
              norm_num
            have hsq4 : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by
              have hp1 : (n:ℝ) + 1 ≤ 2*(n:ℝ) := by linarith [hnR]
              have hp2 : (0:ℝ) ≤ (n:ℝ) + 1 := by linarith
              calc ((n:ℝ)+1)^2 ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ hp2 hp1 2
                _ = 4*(n:ℝ)^2 := by ring
            have h6 : (e:ℝ)*((n:ℝ)+1)^2/(400*n) ≤ (e:ℝ)/100*n := by
              have h6a : (e:ℝ)*((n:ℝ)+1)^2/(400*n) ≤ (e:ℝ)*n/100 := by
                rw [div_le_div_iff₀ (mul_pos (by norm_num) hn0) (by norm_num : (0:ℝ) < 100)]
                nlinarith [hsq4, mul_nonneg (by norm_num : (0:ℝ) ≤ 100) he.le]
              have h6b : (e:ℝ)*n/100 = (e:ℝ)/100*n := by ring
              exact h6a.trans h6b.le
            have h7 := mul_le_mul_of_nonneg_left hA8 hC
            rw [hne] at h7
            linarith [h7, h6]
    -- assemble: tail = main − h-side ≥ −(e/100)n − (e/100)n = −(e/50)n
    have hsplit : ∑ q ∈ Finset.Ioc A (Q1f n), modelCoeff n q * annMassOuter n q
        = (∑ q ∈ Finset.Ioc A (Q1f n), HiWin.F n q * w q)
          - (∑ q ∈ Finset.Ioc A (Q1f n), HiWin.F n q *
              (GoldbachExplicitModeledMajor.kernelMass n
                ((Qf n:ℝ)*(n:ℝ)^(1/6:ℝ)/((q:ℝ)*(n:ℝ))) / q)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 < q := Nat.lt_of_le_of_lt hA1 (Finset.mem_Ioc.mp hq).1
      have hq' : 0 < q := Nat.lt_trans (Nat.zero_lt_one) hq1
      have hqR : (q:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hq')
      have hconn : HiWin.F n q = (q:ℝ) * modelCoeff n q := HiWin_F_eq_modelCoeff n q hq'
      unfold annMassOuter
      simp only [hwdef]
      rw [hconn]
      field_simp
    rw [hsplit]
    have habs := abs_le.mp hhside
    have heq : (e:ℝ)/50*n = 2*((e:ℝ)/100*n) := by ring
    linarith [hmain', habs.1, heq]
  · -- empty window
    have hlt : ¬(A < Q1f n) := by omega
    rw [Finset.Ioc_eq_empty hlt, Finset.sum_empty]
    have hpos : (0:ℝ) ≤ e/50 := le_of_lt (div_pos he (by norm_num : (0:ℝ) < 50))
    linarith [mul_nonneg hpos (Nat.cast_nonneg n)]

/-- **Model floor reduces to the low window.**  With the high-window floor
`high_window_model_floor` (proved above, unconditional) and a *uniform*
low-window floor over every cutoff `Qf n < A ≤ Q1f n`, the full model floor
`WideAnnulusModelFloor` follows: the error budget splits as `1/7 + 1/50 ≤ 1/6`
(low window `(e/7)·n`, high window `(e/50)·n`).  The low window `(Qf n, A]` is
the remaining open core of the model floor. -/
theorem wideAnnulusModelFloor_of_lowFloor (n : ℕ) (hn : 2^63 ≤ n) {e : ℝ} (he : 0 < e)
    (hQflt : Qf n < Q1f n)
    (hlow : ∀ A : ℕ, Qf n < A → A ≤ Q1f n →
      goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/7) * n
        ≤ ∑ q ∈ Finset.Ioc (Qf n) A, modelCoeff n q * annMassOuter n q) :
    WideAnnulusModelFloor n e := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have h67 : (e:ℝ)/7*n ≤ (e:ℝ)/6*n := by
    calc (e:ℝ)/7*n = (e:ℝ)*n*(1/7) := by ring
      _ ≤ (e:ℝ)*n*(1/6) := mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg he.le hn0.le)
      _ = (e:ℝ)/6*n := by ring
  obtain ⟨A₁, hA₁Q, htail⟩ := high_window_model_floor n hn he
  by_cases hA1le : A₁ ≤ Q1f n
  · -- split the model sum at the high-window cutoff A₁
    have hsub : Finset.Ioc A₁ (Q1f n) ⊆ Finset.Ioc (Qf n) (Q1f n) :=
      Finset.Ioc_subset_Ioc_left hA₁Q.le
    have hsd : Finset.Ioc (Qf n) (Q1f n) \ Finset.Ioc A₁ (Q1f n)
        = Finset.Ioc (Qf n) A₁ := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_Ioc]
      omega
    have hfull : wideAnnulusModel n
        = ∑ q ∈ Finset.Ioc (Qf n) A₁, modelCoeff n q * annMassOuter n q
          + ∑ q ∈ Finset.Ioc A₁ (Q1f n), modelCoeff n q * annMassOuter n q := by
      rw [wideAnnulusModel_eq, ← Finset.sum_sdiff hsub, hsd]
    have hlowA := hlow A₁ hA₁Q hA1le
    have hconst2 : (e:ℝ)/7*n + (e/50)*n ≤ (e:ℝ)/6*n := by
      have hpos : (0:ℝ) ≤ e * n := mul_nonneg he.le hn0.le
      calc (e:ℝ)/7*n + (e/50)*n = (e:ℝ)*n*((1:ℝ)/7 + 1/50) := by ring
        _ ≤ (e:ℝ)*n*(1/6) := mul_le_mul_of_nonneg_left (by norm_num) hpos
        _ = (e:ℝ)/6*n := by ring
    show wideAnnulusModel n ≥
      goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/6) * n
    linarith [hfull, hlowA, htail, hconst2]
  · -- A₁ > Q₁: the whole window is "low"; the high tail is empty
    have hlowQ := hlow (Q1f n) hQflt (Nat.le_refl _)
    show wideAnnulusModel n ≥
      goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/6) * n
    rw [wideAnnulusModel_eq]
    linarith [hlowQ, h67]

end HighWindow


section TotientSum

/-! ### An elementary linear bound for the totient-quotient sum

The low window of the model floor needs `Σ_{q ≤ X} q/φ(q) ≤ C·X` with an absolute
`C`.  We prove `C = 4` elementarily (no PNT): `q/φ(q) = ∏_{p | q} p/(p-1) ≤
∏_{p | q} (1 + 2/p) = Σ_{d | q squarefree} 2^{ω(d)}/d`, then swap the divisor
sums and bound `Σ_{d ≤ X} 2^{ω(d)}/d² ≤ 4`, using
`2^{ω(d)} = #{e | d squarefree}` (a second divisor swap) and `Σ_{n ≤ Y} 1/n² ≤ 2`. -/

/-- `p/(p-1) ≤ 1 + 2/p` for `p ≥ 2`. -/
private lemma div_pred_le_one_add_two_div (p : ℕ) (hp : 2 ≤ p) :
    (p:ℝ)/(p-1) ≤ 1 + 2/(p:ℝ) := by
  have hpR : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by
    have h : (0:ℕ) < p := by omega
    exact_mod_cast h
  have hp1 : (0:ℝ) < p - 1 := by
    have h1 : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp
    linarith
  have h2 : 1 + 2/(p:ℝ) = ((p:ℝ)+2)/p := by field_simp
  rw [h2, div_le_div_iff₀ hp1 hp0]
  have he : ((p:ℝ)+2)*((p:ℝ)-1) = (p:ℝ)*(p:ℝ) + (p:ℝ) - 2 := by ring
  linarith [he, hpR]

/-- Expanding `∏_{p ∈ s} (1 + g p)` over the powerset of `s`. -/
lemma prod_one_add_eq_sum_powerset (s : Finset ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ s, (1 + g p) = ∑ t ∈ s.powerset, ∏ p ∈ t, g p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu'
        exact ha (Finset.mem_powerset.mp hu (Finset.mem_insert_self a t))
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
        intro t ht t' ht' h
        ext b
        have hb : (b ∈ insert a t ↔ b ∈ insert a t') := by rw [h]
        have hts : t ⊆ s := Finset.mem_powerset.mp ht
        have hts' : t' ⊆ s := Finset.mem_powerset.mp ht'
        by_cases hba : b = a
        · subst hba
          simp only [Finset.mem_insert] at hb
          exact ⟨fun hmem => absurd (hts hmem) ha, fun hmem => absurd (hts' hmem) ha⟩
        · simp only [Finset.mem_insert, hba, false_or] at hb
          exact hb
      rw [Finset.prod_insert ha, ih, Finset.powerset_insert s a, Finset.sum_union hdisj,
        Finset.sum_image hinj]
      have hstep : ∑ t ∈ s.powerset, ∏ p ∈ insert a t, g p
          = ∑ t ∈ s.powerset, (g a * ∏ p ∈ t, g p) :=
        Finset.sum_congr rfl fun t ht => by
          rw [Finset.prod_insert (fun hmem => ha (Finset.mem_powerset.mp ht hmem))]
      rw [hstep, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring

/-- The prime factors of a product of distinct primes are exactly those primes. -/
private lemma primeFactors_prod_eq {i : Finset ℕ} (hprime : ∀ p ∈ i, p.Prime) :
    (i.val.prod).primeFactors = i := by
  have hid : i.prod (fun x => x) = i.val.prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  have hnz : i.val.prod ≠ 0 := by
    rw [← hid]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hpp, hdvd, -⟩
    have hpp' : Prime p := hpp.prime
    have h2 : p ∣ i.val.toList.prod := by
      rw [Multiset.prod_toList]; exact hdvd
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hpp').mp h2
    have ham : a ∈ i.val := Multiset.mem_toList.mp ha
    have hap : a.Prime := hprime a (by simpa using ham)
    have hpa' : p = a := by
      rcases (Nat.dvd_prime hap).mp hpa with h | h
      · exact absurd h hpp'.ne_one
      · exact h
    have hmem : p ∈ i.val := hpa' ▸ ham
    simpa using hmem
  · intro hp
    refine ⟨hprime p hp, ?_, hnz⟩
    rw [← hid]
    exact Finset.dvd_prod_of_mem (fun x : ℕ => x) hp

/-- Product monotonicity for nonnegative factors (ℝ has no `MulLeftMono` instance). -/
private lemma prod_le_prod_of_nonneg_of_le {ι} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hga : 0 ≤ g a :=
        le_trans (h0 a (Finset.mem_insert_self a s)) (hle a (Finset.mem_insert_self a s))
      have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hles : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
      have hpn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact le_trans
        (mul_le_mul_of_nonneg_right (hle a (Finset.mem_insert_self a s)) hpn)
        (mul_le_mul_of_nonneg_left (ih h0s hles) hga)

/-- The totient quotient as a product over the prime factors. -/
lemma totient_quotient_eq_prod (q : ℕ) (hq : 0 < q) :
    (q:ℝ)/(q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)/(p-1)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hφ := Nat.totient_eq_div_primeFactors_mul q
  have hPdvd : (∏ p ∈ q.primeFactors, p : ℕ) ∣ q := Nat.prod_primeFactors_dvd q
  have hP0 : ((∏ p ∈ q.primeFactors, p : ℕ):ℝ) ≠ 0 := by
    have h : (∏ p ∈ q.primeFactors, p : ℕ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero
    exact fun hc => h (Nat.cast_eq_zero.mp hc)
  have hM0 : ((∏ p ∈ q.primeFactors, (p-1) : ℕ):ℝ) ≠ 0 := by
    have h : (∏ p ∈ q.primeFactors, (p-1) : ℕ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
        have hpos : 0 < p - 1 := by omega
        exact Nat.ne_of_gt hpos
    exact fun hc => h (Nat.cast_eq_zero.mp hc)
  have hcastM : ((∏ p ∈ q.primeFactors, (p-1) : ℕ):ℝ)
      = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
      exact_mod_cast Nat.cast_sub (R := ℝ) hp1
  have hφR : ((q.totient:ℕ):ℝ)
      = ((q:ℝ)/((∏ p ∈ q.primeFactors, p : ℕ):ℝ)) * ((∏ p ∈ q.primeFactors, (p-1) : ℕ):ℝ) := by
    rw [hφ, Nat.cast_mul, Nat.cast_div hPdvd hP0, hcastM]
  have hmid : (q:ℝ)/(((q:ℝ)/((∏ p ∈ q.primeFactors, p : ℕ):ℝ))
        * ((∏ p ∈ q.primeFactors, (p-1) : ℕ):ℝ))
      = ((∏ p ∈ q.primeFactors, p : ℕ):ℝ) / ((∏ p ∈ q.primeFactors, (p-1) : ℕ):ℝ) := by
    field_simp [hq0.ne, hP0, hM0] <;> ring
  rw [hφR, hmid, Nat.cast_prod, hcastM, Finset.prod_div_distrib]

/-- `q/φ(q) ≤ Σ_{d | q squarefree} 2^{ω(d)}/d`. -/
lemma totient_quotient_le_sum_squarefree (q : ℕ) (hq : 0 < q) :
    (q:ℝ)/(q.totient:ℝ)
      ≤ ∑ d ∈ q.divisors.filter (Squarefree ·), 2^(d.primeFactors.card)/(d:ℝ) := by
  have hexp := prod_one_add_eq_sum_powerset q.primeFactors (fun p => 2/(p:ℝ))
  have hprod : ∏ p ∈ q.primeFactors, ((p:ℝ)/(p-1))
      ≤ ∑ i ∈ q.primeFactors.powerset, ∏ p ∈ i, 2/(p:ℝ) := by
    rw [← hexp]
    refine prod_le_prod_of_nonneg_of_le _ _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
      have hp1 : (2:ℝ) ≤ (p:ℝ) := Nat.cast_le.mpr hp2
      exact div_nonneg (Nat.cast_nonneg p) (by linarith)
    · exact div_pred_le_one_add_two_div p (Nat.mem_primeFactors.mp hp).1.two_le
  have hisub : ∀ i ∈ q.primeFactors.powerset, i ⊆ q.primeFactors :=
    fun i hi => Finset.mem_powerset.mp hi
  have hterm : ∀ i ∈ q.primeFactors.powerset,
      ∏ p ∈ i, 2/(p:ℝ) = 2^(i.val.prod.primeFactors.card)/(i.val.prod:ℝ) := by
    intro i hi
    have hprime : ∀ p ∈ i, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hisub i hi hp)).1
    rw [primeFactors_prod_eq hprime]
    have hprodcast : ((i.val.prod : ℕ) : ℝ) = ∏ p ∈ i, (p:ℝ) := by
      have hid : i.prod (fun x => x) = i.val.prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      rw [← hid, Nat.cast_prod]
    rw [hprodcast, Finset.prod_div_distrib, Finset.prod_const]
  have hswap := Nat.sum_divisors_filter_squarefree (Nat.ne_of_gt hq)
    (f := fun d => 2^(d.primeFactors.card)/(d:ℝ))
  have hpf : (UniqueFactorizationMonoid.normalizedFactors q).toFinset = q.primeFactors := by
    rw [UniqueFactorizationMonoid.toFinset_normalizedFactors,
      UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]
  rw [hpf] at hswap
  calc (q:ℝ)/(q.totient:ℝ)
      = ∏ p ∈ q.primeFactors, ((p:ℝ)/(p-1)) := totient_quotient_eq_prod q hq
    _ ≤ ∑ i ∈ q.primeFactors.powerset, ∏ p ∈ i, 2/(p:ℝ) := hprod
    _ = ∑ i ∈ q.primeFactors.powerset, 2^(i.val.prod.primeFactors.card)/(i.val.prod:ℝ) :=
        Finset.sum_congr rfl fun i hi => hterm i hi
    _ ≤ ∑ d ∈ q.divisors.filter (Squarefree ·), 2^(d.primeFactors.card)/(d:ℝ) := by
        rw [hswap]

/-- Divisor-sum swap over a range with a squarefree-divisor filter. -/
lemma sum_divisors_squarefree_swap (X : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors.filter (Squarefree ·), f d q
      = ∑ d ∈ (Finset.Icc 1 X).filter (Squarefree ·), ∑ m ∈ Finset.Icc 1 (X/d), f d (d*m) := by
  classical
  have hq1 : ∀ q ∈ Finset.Icc 1 X, q ≠ 0 := fun q hq => by
    have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    omega
  have hset : ∀ q ∈ Finset.Icc 1 X, q.divisors.filter (Squarefree ·)
      = (Finset.Icc 1 X).filter (fun d => d ∣ q ∧ Squarefree d) := by
    intro q hq
    have hqX : q ≤ X := (Finset.mem_Icc.mp hq).2
    ext d
    constructor
    · intro h
      obtain ⟨hdiv, hsf⟩ := Finset.mem_filter.mp h
      obtain ⟨hdvd, hq0⟩ := Nat.mem_divisors.mp hdiv
      have hd0 : d ≠ 0 := fun hz => hq0 (Nat.zero_dvd.mp (hz ▸ hdvd))
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0,
        le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (hq1 q hq)) hdvd) hqX⟩, hdvd, hsf⟩
    · intro h
      obtain ⟨-, hdvd, hsf⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hq1 q hq⟩, hsf⟩
  have hstep1 : ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors.filter (Squarefree ·), f d q
      = ∑ q ∈ Finset.Icc 1 X,
          ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ q ∧ Squarefree d), f d q :=
    Finset.sum_congr rfl fun q hq => by rw [hset q hq]
  have hstep2 : ∑ q ∈ Finset.Icc 1 X,
        ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ q ∧ Squarefree d), f d q
      = ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
          (if d ∣ q ∧ Squarefree d then f d q else 0 : ℝ) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_filter]
  have hstep3 : ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
        (if d ∣ q ∧ Squarefree d then f d q else 0 : ℝ)
      = ∑ d ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 X,
          (if d ∣ q ∧ Squarefree d then f d q else 0 : ℝ) :=
    Finset.sum_comm
  have hstep4 : ∑ d ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 X,
        (if d ∣ q ∧ Squarefree d then f d q else 0 : ℝ)
      = ∑ d ∈ (Finset.Icc 1 X).filter (Squarefree ·),
          ∑ q ∈ Finset.Icc 1 X, (if d ∣ q ∧ Squarefree d then f d q else 0 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hsf : Squarefree d
    · rw [if_pos hsf]
    · rw [if_neg hsf]
      exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hsf h.2)
  rw [hstep1, hstep2, hstep3, hstep4]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hsf : Squarefree d := (Finset.mem_filter.mp hd).2
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hzero : ∑ q ∈ Finset.Icc 1 X, ((if d ∣ q ∧ Squarefree d then f d q else 0 : ℝ))
      = ∑ q ∈ Finset.Icc 1 X, (if d ∣ q then f d q else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases hdq : d ∣ q
    · rw [if_pos (And.intro hdq hsf), if_pos hdq]
    · rw [if_neg (fun h => hdq h.1), if_neg hdq]
  have hback : ∑ q ∈ Finset.Icc 1 X, (if d ∣ q then f d q else 0)
      = ∑ q ∈ (Finset.Icc 1 X).filter (fun q => d ∣ q), f d q := by
    rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun m : ℕ => d*m) ↑(Finset.Icc 1 (X/d)) := by
    intro m hm m' hm' h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm hm'
    exact Nat.mul_left_cancel (by omega) h
  have hmap : ∑ q ∈ (Finset.Icc 1 X).filter (fun q => d ∣ q), f d q
      = ∑ m ∈ Finset.Icc 1 (X/d), f d (d*m) := by
    have himage : (Finset.Icc 1 X).filter (fun q => d ∣ q)
        = (Finset.Icc 1 (X/d)).image (fun m => d*m) := by
      ext q
      constructor
      · intro h
        obtain ⟨h1, hdvd⟩ := Finset.mem_filter.mp h
        have h1' : 1 ≤ q := (Finset.mem_Icc.mp h1).1
        have h2 : q ≤ X := (Finset.mem_Icc.mp h1).2
        have hle : d ≤ q := Nat.le_of_dvd (by omega) hdvd
        refine Finset.mem_image.mpr ⟨q/d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · exact (Nat.le_div_iff_mul_le hd1).mpr (by rwa [one_mul])
        · exact Nat.div_le_div_right h2
        · show d * (q/d) = q
          rw [mul_comm, Nat.div_mul_cancel hdvd]
      · intro h
        obtain ⟨m, hm, hq⟩ := Finset.mem_image.mp h
        have hq' : q = d * m := hq.symm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2 : m ≤ X/d := (Finset.mem_Icc.mp hm).2
        have hle : d * m ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm2
        subst hq'
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.dvd_mul_right d m⟩
        · have hp : 0 < d * m := Nat.mul_pos (by omega) (by omega)
          omega
        · exact hle
    rw [himage, Finset.sum_image hinj]
  rw [hzero, hback, hmap]

/-- `Σ_{n ≤ Y} 1/n² ≤ 2 − 1/Y` for `Y ≥ 1`. -/
lemma sum_inv_sq_le_sub (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ e ∈ Finset.Icc 1 Y, 1/((e:ℝ)*(e:ℝ)) ≤ 2 - 1/(Y:ℝ) := by
  revert hY
  induction Y with
  | zero =>
      intro _
      have hE : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hE]
  | succ Y ih =>
      intro hY
      by_cases hY1 : 1 ≤ Y
      · rw [Nat.cast_add_one]
        have ih' := ih hY1
        have hdec : Finset.Icc 1 (Y+1) = Finset.Icc 1 Y ∪ {(Y:ℕ)+1} := by
          ext e
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
          omega
        have hdisj : Disjoint (Finset.Icc 1 Y) {(Y:ℕ)+1} := by
          rw [Finset.disjoint_singleton_right]
          simp only [Finset.mem_Icc]
          omega
        have h1 : (0:ℝ) < Y := by exact_mod_cast hY1
        have hYp : (0:ℝ) < (Y:ℝ) + 1 := by linarith
        have hY0' : (Y:ℝ) ≠ 0 := ne_of_gt h1
        have hY1' : ((Y:ℝ)+1) ≠ 0 := by linarith
        have hkey : 1/(((Y:ℝ)+1)*((Y:ℝ)+1)) ≤ 1/(Y:ℝ) - 1/((Y:ℝ)+1) := by
          have h4 : 1/(Y:ℝ) - 1/((Y:ℝ)+1) = 1/((Y:ℝ)*((Y:ℝ)+1)) := by
            field_simp [hY0', hY1'] <;> ring
          rw [h4, div_le_div_iff₀ (mul_pos hYp hYp) (mul_pos h1 hYp)]
          have e1 : (Y:ℝ)*((Y:ℝ)+1) = (Y:ℝ)*(Y:ℝ) + (Y:ℝ) := by ring
          have e2 : ((Y:ℝ)+1)*((Y:ℝ)+1) = (Y:ℝ)*(Y:ℝ) + 2*(Y:ℝ) + 1 := by ring
          linarith [e1, e2]
        calc ∑ e ∈ Finset.Icc 1 (Y+1), 1/((e:ℝ)*(e:ℝ))
            = ∑ e ∈ Finset.Icc 1 Y, 1/((e:ℝ)*(e:ℝ)) + 1/(((Y:ℝ)+1)*((Y:ℝ)+1)) := by
              rw [hdec, Finset.sum_union hdisj, Finset.sum_singleton, Nat.cast_add_one]
          _ ≤ (2 - 1/(Y:ℝ)) + 1/(((Y:ℝ)+1)*((Y:ℝ)+1)) := by linarith [ih']
          _ ≤ 2 - 1/((Y:ℝ)+1) := by linarith [hkey]
      · have hY0 : Y = 0 := by omega
        subst hY0
        have hdec : Finset.Icc 1 (0+1) = {(1:ℕ)} := by
          ext e
          simp only [Finset.mem_Icc, Finset.mem_singleton]
          omega
        rw [show (0:ℕ)+1 = 1 by norm_num, hdec, Finset.sum_singleton]
        norm_num

/-- `Σ_{n ≤ Y} 1/n² ≤ 2`. -/
lemma sum_inv_sq_le_two (Y : ℕ) : ∑ e ∈ Finset.Icc 1 Y, 1/((e:ℝ)*(e:ℝ)) ≤ 2 := by
  by_cases hY : 1 ≤ Y
  · have h1 := sum_inv_sq_le_sub Y hY
    have h2 : (0:ℝ) ≤ 1/(Y:ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg Y)
    linarith
  · have hemp : Finset.Icc 1 Y = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]
    simp

/-- `2^{ω(d)} = #{e | d squarefree divisor of d}`. -/
lemma card_squarefree_divisors (d : ℕ) (hd : d ≠ 0) :
    (d.divisors.filter (Squarefree ·)).card = 2^(d.primeFactors.card) := by
  have h := Nat.sum_divisors_filter_squarefree hd (f := fun _ => (1:ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset] at h
  have hpf : (UniqueFactorizationMonoid.normalizedFactors d).toFinset = d.primeFactors := by
    rw [UniqueFactorizationMonoid.toFinset_normalizedFactors,
      ← UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]
  rw [hpf] at h
  exact h

/-- `Σ_{d ≤ X} 2^{ω(d)}/d² ≤ 4`. -/
lemma sum_two_pow_omega_div_sq_le_four (X : ℕ) :
    ∑ d ∈ Finset.Icc 1 X, 2^(d.primeFactors.card)/((d:ℝ)*(d:ℝ)) ≤ 4 := by
  have hcard : ∀ d ∈ Finset.Icc 1 X, 2^(d.primeFactors.card)/((d:ℝ)*(d:ℝ))
      = ∑ e ∈ d.divisors.filter (Squarefree ·), 1/((d:ℝ)*(d:ℝ)) := by
    intro d hd
    have h1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : d ≠ 0 := by omega
    have h := card_squarefree_divisors d hd0
    rw [Finset.sum_const, nsmul_eq_mul, h, Nat.cast_pow, mul_one_div] <;> norm_num
  calc ∑ d ∈ Finset.Icc 1 X, 2^(d.primeFactors.card)/((d:ℝ)*(d:ℝ))
      = ∑ d ∈ Finset.Icc 1 X, ∑ e ∈ d.divisors.filter (Squarefree ·), 1/((d:ℝ)*(d:ℝ)) :=
        Finset.sum_congr rfl fun d hd => hcard d hd
    _ = ∑ e ∈ (Finset.Icc 1 X).filter (Squarefree ·), ∑ m ∈ Finset.Icc 1 (X/e),
          (fun q : ℕ => 1/((q:ℝ)*(q:ℝ))) (e*m) :=
        sum_divisors_squarefree_swap X (fun e q => 1/((q:ℝ)*(q:ℝ)))
    _ ≤ ∑ e ∈ (Finset.Icc 1 X).filter (Squarefree ·), (1/((e:ℝ)*(e:ℝ))) * 2 := by
        refine Finset.sum_le_sum fun e he => ?_
        have hsplit : ∑ m ∈ Finset.Icc 1 (X/e), (fun q : ℕ => 1/((q:ℝ)*(q:ℝ))) (e*m)
            = (1/((e:ℝ)*(e:ℝ))) * ∑ m ∈ Finset.Icc 1 (X/e), 1/((m:ℝ)*(m:ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
          have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have he0 : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
          rw [Nat.cast_mul]
          ring
        rw [hsplit]
        have h2 := sum_inv_sq_le_two (X/e)
        have h3 : (0:ℝ) ≤ 1/((e:ℝ)*(e:ℝ)) :=
          div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg e) (Nat.cast_nonneg e))
        exact mul_le_mul_of_nonneg_left h2 h3
    _ = 2 * ∑ e ∈ (Finset.Icc 1 X).filter (Squarefree ·), 1/((e:ℝ)*(e:ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    _ ≤ 2 * ∑ e ∈ Finset.Icc 1 X, 1/((e:ℝ)*(e:ℝ)) := by
        rw [Finset.sum_filter]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by norm_num)
        by_cases hsf : Squarefree e
        · rw [if_pos hsf]
        · rw [if_neg hsf]
          exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg e) (Nat.cast_nonneg e))
    _ ≤ 2 * 2 := by
        refine mul_le_mul_of_nonneg_left (sum_inv_sq_le_two X) (by norm_num)
    _ = 4 := by norm_num

/-- **The totient-quotient sum is linear**: `Σ_{q ≤ X} q/φ(q) ≤ 4X`. -/
theorem sum_totient_quotient_le (X : ℕ) :
    ∑ q ∈ Finset.Icc 1 X, (q:ℝ)/(q.totient:ℝ) ≤ 4 * X := by
  calc ∑ q ∈ Finset.Icc 1 X, (q:ℝ)/(q.totient:ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors.filter (Squarefree ·),
          2^(d.primeFactors.card)/(d:ℝ) :=
        Finset.sum_le_sum fun q hq => totient_quotient_le_sum_squarefree q
          (by have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1; omega)
    _ = ∑ d ∈ (Finset.Icc 1 X).filter (Squarefree ·), ∑ m ∈ Finset.Icc 1 (X/d),
          2^(d.primeFactors.card)/(d:ℝ) :=
        sum_divisors_squarefree_swap X (fun d q => 2^(d.primeFactors.card)/(d:ℝ))
    _ ≤ ∑ d ∈ (Finset.Icc 1 X).filter (Squarefree ·),
          (X:ℝ)*(2^(d.primeFactors.card)/((d:ℝ)*(d:ℝ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have h1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdX : d ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
        have hX1 : 1 ≤ X := by omega
        have hd0 : (0:ℝ) < d := by exact_mod_cast h1
        have hdz : (d:ℝ) ≠ 0 := ne_of_gt hd0
        have hc : ∑ m ∈ Finset.Icc 1 (X/d), 2^(d.primeFactors.card)/(d:ℝ)
            = (Finset.Icc 1 (X/d)).card • (2^(d.primeFactors.card)/(d:ℝ)) := by
          rw [Finset.sum_const]
        have hcardIcc : (Finset.Icc 1 (X/d)).card = X/d := by
          rw [Nat.card_Icc 1 (X/d), Nat.add_sub_cancel]
        have ha : (0:ℝ) ≤ 2^(d.primeFactors.card)/(d:ℝ) :=
          div_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (Nat.cast_nonneg d)
        rw [hc, hcardIcc, nsmul_eq_mul]
        refine le_trans (mul_le_mul_of_nonneg_right Nat.cast_div_le ha) ?_
        exact le_of_eq (by field_simp [hdz] <;> ring)
    _ = (X:ℝ) * ∑ d ∈ (Finset.Icc 1 X).filter (Squarefree ·),
          2^(d.primeFactors.card)/((d:ℝ)*(d:ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (X:ℝ) * ∑ d ∈ Finset.Icc 1 X, 2^(d.primeFactors.card)/((d:ℝ)*(d:ℝ)) := by
        rw [Finset.sum_filter]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (Nat.cast_nonneg X)
        by_cases hsf : Squarefree d
        · rw [if_pos hsf]
        · rw [if_neg hsf]
          exact div_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
            (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d))
    _ ≤ (X:ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_two_pow_omega_div_sq_le_four X) (by positivity)
    _ ≤ (4:ℝ) * (X:ℝ) := by rw [mul_comm]

end TotientSum

/-! ### T(N) = Σ_{m≤N} m/φ(m)² ≤ 36·(1+ln N)：低窗 model floor 的计数核心 -/

section TotientSquareSum

open Nat


/-! #### 基础：调和和与 1/n³ 有限和 -/

/-- 调和和 ≤ 1 + ln N。 -/
theorem tb_harmonic (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, (1:ℝ)/i) ≤ 1 + Real.log N := by
  have step : ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (1:ℝ)/i) ≤ 1 + Real.log (n:ℝ) →
      (∑ i ∈ Finset.Icc 1 (n+1), (1:ℝ)/i) ≤ 1 + Real.log ((n+1:ℕ):ℝ) := by
    intro n hn h
    have hins : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (n+1:ℕ) ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
    rw [hins, Finset.sum_insert hnotmem, Nat.cast_add_one]
    have hkey : (1:ℝ)/(↑n + 1) ≤ Real.log (↑n + 1) - Real.log (n:ℝ) := by
      have hx : (0:ℝ) < (↑n + 1)/(n:ℝ) := div_pos (by positivity) (by positivity)
      have h := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div] at h
      have h2 : (1:ℝ) - (n:ℝ)/(↑n + 1) = 1/(↑n + 1) := by field_simp; ring
      rw [h2] at h
      rwa [Real.log_div (by positivity) (by positivity)] at h
    linarith
  induction N with
  | zero => simp <;> norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · subst h0; simp <;> norm_num
    · exact step k hp ih

/-- 1/i³ 的有限和 ≤ 3/2（伸缩）。 -/
theorem tb_sum_inv_cube (K : ℕ) : (∑ i ∈ Finset.Icc 1 K, (1:ℝ)/i^3) ≤ 3/2 := by
  have step : ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (1:ℝ)/i^3) + 1/(2*(n:ℝ)^2) ≤ 3/2 →
      (∑ i ∈ Finset.Icc 1 (n+1), (1:ℝ)/i^3) + 1/(2*((n+1:ℕ):ℝ)^2) ≤ 3/2 := by
    intro n hn h
    have hins : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (n+1:ℕ) ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
    rw [hins, Finset.sum_insert hnotmem, Nat.cast_add_one]
    have hx : (1:ℝ)/(↑n + 1)^3 + 1/(2*(↑n + 1)^2) ≤ 1/(2*(n:ℝ)^2) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*(n:ℝ)^2)]
      have hcomb : ((1:ℝ)/(↑n + 1)^3 + 1/(2*(↑n + 1)^2)) * (2*(n:ℝ)^2)
          = ((n:ℝ)^2*(↑n + 3))/(↑n + 1)^3 := by field_simp; ring
      rw [hcomb]
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have inv : ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (1:ℝ)/i^3) + 1/(2*(n:ℝ)^2) ≤ 3/2 := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (by norm_num)
    | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with h0 | hp
      · subst h0; simp <;> norm_num
      · exact step k hp (ih hp)
  by_cases hK : 1 ≤ K
  · have h := inv K hK
    have ht : (0:ℝ) ≤ 1/(2*(K:ℝ)^2) := div_nonneg zero_le_one (by positivity)
    linarith
  · push_neg at hK
    have hemp : Finset.Icc 1 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num

/-! #### 倍数和的重排 -/

/-- k 的倍数上的和 = k·j 重排。 -/
theorem tb_sum_multiples (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (F : ℕ → ℝ) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m => k ∣ m), F m)
      = ∑ j ∈ Finset.Icc 1 (N / k), F (k * j) := by
  have himage : (Finset.Icc 1 N).filter (fun m => k ∣ m)
      = Finset.image (fun j => k * j) (Finset.Icc 1 (N / k)) := by
    apply Finset.ext
    intro m
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hkd⟩
      obtain ⟨c, hc⟩ := hkd
      have hklem : k ≤ m := Nat.le_of_dvd (by linarith) ⟨c, hc⟩
      refine ⟨m / k, ⟨Nat.div_pos hklem (by linarith : (0:ℕ) < k), Nat.div_le_div_right h2⟩, ?_⟩
      rw [Nat.mul_div_cancel' ⟨c, hc⟩]
    · rintro ⟨j, hjmem, hjm⟩
      obtain ⟨hj1, hjle⟩ := hjmem
      rw [← hjm]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · have h1 : j * k ≤ (N / k) * k := Nat.mul_le_mul_right k hjle
        rw [mul_comm] at h1
        have h2 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
        linarith
      · exact Nat.dvd_mul_right k j
  rw [himage, Finset.sum_image]
  intro j _ j' _ h
  exact Nat.mul_left_cancel (by linarith : 0 < k) h

/-! #### 逐点界：n/φ(n) ≤ 2^ω(n) -/

/-- 乘积单调性（ℝ，非负因子）。 -/
theorem tb_prod_le_prod {ι} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : (0:ℝ) ≤ g a :=
      le_trans (h0 a (Finset.mem_insert_self a s)) (hle a (Finset.mem_insert_self a s))
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hles : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hpn : (0:ℝ) ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans
      (mul_le_mul_of_nonneg_right (hle a (Finset.mem_insert_self a s)) hpn)
      (mul_le_mul_of_nonneg_left (ih h0s hles) hga)

/-- `n/φ(n) ≤ 2^ω(n)`。 -/
theorem tb_totient_quotient_le_two_pow (j : ℕ) (hj : 0 < j) :
    (j:ℝ)/(Nat.totient j : ℝ) ≤ 2^(j.primeFactors.card) := by
  have h := totient_quotient_eq_prod j hj
  rw [h, ← Finset.prod_const]
  have hle : ∀ p ∈ j.primeFactors, (p:ℝ)/(p-1) ≤ 2 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    have hpR : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
    have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
    rw [div_le_iff₀ hp1]
    nlinarith
  have h0 : ∀ p ∈ j.primeFactors, (0:ℝ) ≤ (p:ℝ)/(p-1) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    have hpR : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
    exact div_nonneg (Nat.cast_nonneg p) (by linarith)
  exact tb_prod_le_prod _ _ _ h0 hle

/-! #### 三个加权和 -/

/-- `Σ_{j≤N} 1/(φ(j)·j) ≤ 4`。 -/
theorem tb_sum_inv_phi_mul (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (1:ℝ)/((Nat.totient j : ℝ) * j)) ≤ 4 := by
  have hpt : ∀ j ∈ Finset.Icc 1 N, (1:ℝ)/((Nat.totient j : ℝ) * j)
      ≤ 2^(j.primeFactors.card)/((j:ℝ)*(j:ℝ)) := by
    intro j hj
    have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hφ0 : (0:ℝ) < Nat.totient j := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    field_simp
    have h2 := tb_totient_quotient_le_two_pow j (by omega)
    rw [div_le_iff₀ hφ0, mul_comm] at h2
    linarith
  exact le_trans (Finset.sum_le_sum (fun j hj => hpt j hj)) (sum_two_pow_omega_div_sq_le_four N)

set_option maxHeartbeats 10000000 in
/-- `Σ_{c≤N} 2^ω(c)/c³ ≤ 9/4`。 -/
theorem tb_sum_two_pow_omega_div_cube (N : ℕ) :
    (∑ c ∈ Finset.Icc 1 N, 2^(c.primeFactors.card)/((c:ℝ)^3)) ≤ 9/4 := by
  have hcard : ∀ c ∈ Finset.Icc 1 N, 2^(c.primeFactors.card)/((c:ℝ)^3)
      = ∑ d ∈ c.divisors.filter (Squarefree ·), (1:ℝ)/c^3 := by
    intro c hc
    have h1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hc0 : c ≠ 0 := by omega
    have h := card_squarefree_divisors c hc0
    rw [Finset.sum_const, nsmul_eq_mul, h, Nat.cast_pow, mul_one_div] <;> norm_num
  have hstep1 : (∑ c ∈ Finset.Icc 1 N, 2^(c.primeFactors.card)/((c:ℝ)^3))
      = ∑ c ∈ Finset.Icc 1 N, ∑ d ∈ c.divisors.filter (Squarefree ·), (1:ℝ)/c^3 :=
    Finset.sum_congr rfl (fun c hc => hcard c hc)
  have hstep2 : (∑ c ∈ Finset.Icc 1 N, ∑ d ∈ c.divisors.filter (Squarefree ·), (1:ℝ)/c^3)
      = ∑ d ∈ (Finset.Icc 1 N).filter (Squarefree ·), ∑ m ∈ Finset.Icc 1 (N/d),
          (1:ℝ)/((d*m : ℕ):ℝ)^3 :=
    sum_divisors_squarefree_swap N (fun d c => (1:ℝ)/c^3)
  have hstep3 : (∑ d ∈ (Finset.Icc 1 N).filter (Squarefree ·),
      ∑ m ∈ Finset.Icc 1 (N/d), (1:ℝ)/((d*m : ℕ):ℝ)^3)
      = ∑ d ∈ (Finset.Icc 1 N).filter (Squarefree ·),
          ∑ m ∈ Finset.Icc 1 (N/d), ((1:ℝ)/d^3) * ((1:ℝ)/m^3) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have h1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul]
    field_simp
  have hstep4 : (∑ d ∈ (Finset.Icc 1 N).filter (Squarefree ·),
      ∑ m ∈ Finset.Icc 1 (N/d), ((1:ℝ)/d^3) * ((1:ℝ)/m^3)) ≤ ((3:ℝ)/2) * ((3:ℝ)/2) := by
    have hinner : ∀ d ∈ (Finset.Icc 1 N).filter (Squarefree ·),
        (∑ m ∈ Finset.Icc 1 (N/d), ((1:ℝ)/d^3) * ((1:ℝ)/m^3)) ≤ ((1:ℝ)/d^3) * ((3:ℝ)/2) := by
      intro d hd
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tb_sum_inv_cube (N/d))
        (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg d) 3))
    have hsub : (∑ d ∈ (Finset.Icc 1 N).filter (Squarefree ·), (1:ℝ)/d^3)
        ≤ ∑ d ∈ Finset.Icc 1 N, (1:ℝ)/d^3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg d) 3))
    refine le_trans (Finset.sum_le_sum (fun d hd => hinner d hd)) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsub.trans (tb_sum_inv_cube N)) (by norm_num)
  rw [hstep1, hstep2, hstep3]
  exact le_trans hstep4 (by norm_num)

/-! #### T(N) = Σ_{m≤N} m/φ(m)² ≤ 36·(1+ln N) -/

/-- `Σ_{j≤X} 1/(j·φ(j)) ≤ 4`（经 `1/(jφj) ≤ 2^ω(j)/j²`）。 -/
theorem tb_sum_inv_totient_mul_le_four (X : ℕ) :
    (∑ j ∈ Finset.Icc 1 X, 1/((j:ℝ)*(Nat.totient j : ℝ))) ≤ 4 := by
  have hpt : ∀ j ∈ Finset.Icc 1 X, 1/((j:ℝ)*(Nat.totient j : ℝ))
      ≤ 2^(j.primeFactors.card)/((j:ℝ)*(j:ℝ)) := by
    intro j hj
    have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : (0:ℝ) < (j:ℝ) := by positivity
    have hφ0 : (0:ℝ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hkey : (j:ℝ) ≤ 2^(j.primeFactors.card) * (Nat.totient j : ℝ) := by
      have h := tb_totient_quotient_le_two_pow j (by omega)
      rwa [div_le_iff₀ hφ0] at h
    rw [div_le_div_iff₀ (mul_pos hj0 hφ0) (mul_pos hj0 hj0)]
    nlinarith [mul_le_mul_of_nonneg_right hkey (by positivity : (0:ℝ) ≤ (j:ℝ))]
  exact le_trans (Finset.sum_le_sum hpt) (sum_two_pow_omega_div_sq_le_four X)

/-- 平方自由除子和写成大范围上的指示函数和。 -/
theorem tb_sum_divsf_indicator {N : ℕ} (m : ℕ) (hm : 1 ≤ m) (hmv : m ≤ N) (g : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (Squarefree ·), g d)
      = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m ∧ Squarefree d then g d else 0) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hsub : m.divisors.filter (Squarefree ·) ⊆ Finset.Icc 1 N := by
    intro d hd
    have hdm : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd0 : d ≠ 0 := by
      intro h
      subst h
      exact hm0 (Nat.eq_zero_of_zero_dvd hdm)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0),
      Nat.le_trans (Nat.le_of_dvd (by omega : (0:ℕ) < m) hdm) hmv⟩
  have hA : (∑ d ∈ m.divisors.filter (Squarefree ·),
      (if d ∈ m.divisors.filter (Squarefree ·) then g d else 0))
      = ∑ d ∈ m.divisors.filter (Squarefree ·), g d :=
    Finset.sum_congr rfl (fun d hd => by rw [if_pos hd])
  have hB : (∑ d ∈ m.divisors.filter (Squarefree ·),
      (if d ∈ m.divisors.filter (Squarefree ·) then g d else 0))
      = ∑ d ∈ Finset.Icc 1 N, (if d ∈ m.divisors.filter (Squarefree ·) then g d else 0) :=
    Finset.sum_subset hsub (fun d _ hnot => by rw [if_neg (fun h => hnot h)])
  have hC : (∑ d ∈ Finset.Icc 1 N, (if d ∈ m.divisors.filter (Squarefree ·) then g d else 0))
      = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m ∧ Squarefree d then g d else 0) :=
    Finset.sum_congr rfl (fun d _ => by
      by_cases h : d ∣ m ∧ Squarefree d
      · have hmem : d ∈ m.divisors.filter (Squarefree ·) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hm0⟩, h.2⟩
        rw [if_pos hmem, if_pos h]
      · have hnot : ¬(d ∈ m.divisors.filter (Squarefree ·)) := fun hc =>
          h ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp hc).1).1, (Finset.mem_filter.mp hc).2⟩
        rw [if_neg hnot, if_neg h])
  exact hA.symm.trans (hB.trans hC)

/-- 除子和写成大范围上的指示函数和。 -/
theorem tb_sum_div_indicator {N : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkv : k ≤ N) (g : ℕ → ℝ) :
    (∑ c ∈ k.divisors, g c) = ∑ c ∈ Finset.Icc 1 N, (if c ∣ k then g c else 0) := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hsub : k.divisors ⊆ Finset.Icc 1 N := by
    intro c hc
    have hck : c ∣ k := (Nat.mem_divisors.mp hc).1
    have hc0 : c ≠ 0 := by
      intro h
      subst h
      exact absurd (Nat.eq_zero_of_zero_dvd hck) hk0
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hc0),
      Nat.le_trans (Nat.le_of_dvd (by omega : (0:ℕ) < k) hck) hkv⟩
  have hA : (∑ c ∈ k.divisors, (if c ∈ k.divisors then g c else 0))
      = ∑ c ∈ k.divisors, g c := Finset.sum_congr rfl (fun c hc => by rw [if_pos hc])
  have hB : (∑ c ∈ k.divisors, (if c ∈ k.divisors then g c else 0))
      = ∑ c ∈ Finset.Icc 1 N, (if c ∈ k.divisors then g c else 0) :=
    Finset.sum_subset hsub (fun c _ hnot => by rw [if_neg (fun h => hnot h)])
  have hC : (∑ c ∈ Finset.Icc 1 N, (if c ∈ k.divisors then g c else 0))
      = ∑ c ∈ Finset.Icc 1 N, (if c ∣ k then g c else 0) :=
    Finset.sum_congr rfl (fun c _ => by
      by_cases h : c ∣ k
      · have hmem : c ∈ k.divisors := Nat.mem_divisors.mpr ⟨h, hk0⟩
        rw [if_pos hmem, if_pos h]
      · have hnot : ¬(c ∈ k.divisors) := fun hc => h (Nat.mem_divisors.mp hc).1
        rw [if_neg hnot, if_neg h])
  exact hA.symm.trans (hB.trans hC)

/-- 恒等式 `∑_{d∣m, sqfree} 1/φ(d) = m/φ(m)` 的实数版本。 -/
theorem tb_sum_inv_totient_eq_real (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))
      = (m:ℝ)/(Nat.totient m : ℝ) := by
  have h := sum_inv_totient_eq m hm
  have h2 : (((∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℚ)/(Nat.totient d : ℚ)) : ℚ) : ℝ)
      = (((m:ℚ)/(Nat.totient m : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast [Rat.cast_sum] at h2
  exact h2

/-- 每个固定 `c` 的内层和 `Σ_{d≤N, c∣d} 1/(d·φ(d)) ≤ 4/(c·φ(c))`。 -/
theorem tb_inner_cbound (N : ℕ) (c : ℕ) (hc : 1 ≤ c) :
    (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d), 1/((d:ℝ)*(Nat.totient d : ℝ)))
      ≤ 4/((c:ℝ)*(Nat.totient c : ℝ)) := by
  have hc0 : (c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφc0 : (0:ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [tb_sum_multiples c hc N (fun d => 1/((d:ℝ)*(Nat.totient d : ℝ)))]
  have hpt : ∀ j ∈ Finset.Icc 1 (N/c),
      1/(((c*j:ℕ):ℝ)*(Nat.totient (c*j) : ℝ))
        ≤ (1/((c:ℝ)*(Nat.totient c : ℝ))) * (1/((j:ℝ)*(Nat.totient j : ℝ))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((Nat.totient c : ℝ)*(Nat.totient j : ℝ)) ≤ (Nat.totient (c*j) : ℝ) := by
      exact_mod_cast Nat.totient_super_multiplicative c j
    have hkey : ((c:ℝ)*(Nat.totient c : ℝ))*((j:ℝ)*(Nat.totient j : ℝ))
        ≤ ((c*j:ℕ):ℝ)*(Nat.totient (c*j) : ℝ) := by
      calc ((c:ℝ)*(Nat.totient c : ℝ))*((j:ℝ)*(Nat.totient j : ℝ))
          = ((c:ℝ)*(j:ℝ))*((Nat.totient c : ℝ)*(Nat.totient j : ℝ)) := by ring
        _ ≤ ((c:ℝ)*(j:ℝ))*(Nat.totient (c*j) : ℝ) := by
            exact mul_le_mul_of_nonneg_left hcast (by positivity)
        _ = ((c*j:ℕ):ℝ)*(Nat.totient (c*j) : ℝ) := by rw [Nat.cast_mul]
    have hden1 : (0:ℝ) < ((c*j:ℕ):ℝ)*(Nat.totient (c*j) : ℝ) := by positivity
    have hden2 : (0:ℝ) < ((c:ℝ)*(Nat.totient c : ℝ))*((j:ℝ)*(Nat.totient j : ℝ)) := by
      positivity
    have hconv : (1/((c:ℝ)*(Nat.totient c : ℝ))) * (1/((j:ℝ)*(Nat.totient j : ℝ)))
        = 1/(((c:ℝ)*(Nat.totient c : ℝ))*((j:ℝ)*(Nat.totient j : ℝ))) := by
      field_simp
    rw [hconv, div_le_div_iff₀ hden1 hden2, one_mul, one_mul]
    exact hkey
  calc (∑ j ∈ Finset.Icc 1 (N/c), 1/(((c*j:ℕ):ℝ)*(Nat.totient (c*j) : ℝ)))
      ≤ (1/((c:ℝ)*(Nat.totient c : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (N/c), 1/((j:ℝ)*(Nat.totient j : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j hj => hpt j hj)
    _ ≤ (1/((c:ℝ)*(Nat.totient c : ℝ))) * 4 := by
        exact mul_le_mul_of_nonneg_left (tb_sum_inv_totient_mul_le_four (N/c)) (by positivity)
    _ = 4/((c:ℝ)*(Nat.totient c : ℝ)) := by field_simp

set_option maxHeartbeats 10000000 in
/-- **核心计数**：`Σ_{d,e≤N} 1/(lcm(d,e)·φ(d)·φ(e)) ≤ 36`。 -/
theorem tb_lcm_totient_sum_le (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) ≤ 36 := by
  classical
  by_cases hN1 : 1 ≤ N
  case neg =>
    have hN0 : N = 0 := by omega
    subst hN0
    simp
  ·
    -- 0. 逐点：1/lcm = gcd/(d·e)
    have hgcd : ∀ d ∈ Finset.Icc 1 N, ∀ e ∈ Finset.Icc 1 N,
        1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
          = ((Nat.gcd d e : ℝ))/(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
      intro d hd e he
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hgl : ((Nat.gcd d e : ℝ)*(Nat.lcm d e : ℝ)) = (d:ℝ)*(e:ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      have hφd0 : (Nat.totient d : ℝ) ≠ 0 := by
        have h : (0:ℕ) < d := by omega
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr h)
      have hφe0 : (Nat.totient e : ℝ) ≠ 0 := by
        have h : (0:ℕ) < e := by omega
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr h)
      have hlc0 : (Nat.lcm d e : ℝ) ≠ 0 := by
        have h : (0:ℕ) < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
        exact_mod_cast ne_of_gt h
      have hgc0 : (Nat.gcd d e : ℝ) ≠ 0 := by
        have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
        have hne : ¬(Nat.gcd d e = 0) := by
          intro h0
          exact absurd (Nat.eq_zero_of_zero_dvd (h0 ▸ hgd)) (by omega)
        exact Nat.cast_ne_zero.mpr hne
      have hs1 : (1:ℝ)/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
          = (1/(Nat.lcm d e : ℝ)) * (1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ))) := by
        field_simp
      have hs2 : (1:ℝ)/(Nat.lcm d e : ℝ) = (Nat.gcd d e : ℝ)/((d:ℝ)*(e:ℝ)) := by
        rw [← hgl]
        field_simp
      have hs3 : ((Nat.gcd d e : ℝ))/(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
          = ((Nat.gcd d e : ℝ)/((d:ℝ)*(e:ℝ))) * (1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ))) := by
        field_simp
      rw [hs1, hs2, hs3]
    -- 1. gcd(d,e) = Σ_{c≤N} [c∣d][c∣e]·φ(c)
    have hgcdsum : ∀ d ∈ Finset.Icc 1 N, ∀ e ∈ Finset.Icc 1 N,
        (Nat.gcd d e : ℝ)
          = ∑ c ∈ Finset.Icc 1 N, (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0) := by
      intro d hd e he
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
      have hgd1 : 1 ≤ Nat.gcd d e := by
        by_contra h
        have h0 : Nat.gcd d e = 0 := by omega
        exact absurd (Nat.eq_zero_of_zero_dvd (h0 ▸ hgd)) (by omega)
      have hgdN : Nat.gcd d e ≤ N := Nat.le_trans
        (Nat.le_of_dvd (by omega) hgd) (Finset.mem_Icc.mp hd).2
      have h0 : (Nat.gcd d e : ℝ) = ∑ c ∈ (Nat.gcd d e).divisors, (Nat.totient c : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd d e)).symm
      rw [h0, tb_sum_div_indicator (Nat.gcd d e) hgd1 hgdN (fun c => (Nat.totient c : ℝ))]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : c ∣ d ∧ c ∣ e
      · rw [if_pos hc, if_pos (Nat.dvd_gcd_iff.mpr hc)]
      · rw [if_neg (fun hcc => hc (Nat.dvd_gcd_iff.mp hcc)), if_neg (fun hcc => hc hcc)]
    -- 2. 逐 c 分解
    have hcstep : ∀ c ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0)
              /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
        = (Nat.totient c : ℝ) * (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d),
              1/((d:ℝ)*(Nat.totient d : ℝ)))^2 := by
      intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hinner : ∀ d ∈ Finset.Icc 1 N,
          (∑ e ∈ Finset.Icc 1 N,
              (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0)
                /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
          = (if c ∣ d then (∑ e ∈ (Finset.Icc 1 N).filter (fun e => c ∣ e),
                1/((e:ℝ)*(Nat.totient e : ℝ)))
                * ((Nat.totient c : ℝ)/((d:ℝ)*(Nat.totient d : ℝ))) else 0) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hφd0 : (Nat.totient d : ℝ) ≠ 0 := by
          have h : (0:ℕ) < d := by omega
          exact_mod_cast ne_of_gt (Nat.totient_pos.mpr h)
        by_cases hcd : c ∣ d
        · rw [if_pos hcd]
          have hconv : ∀ e : ℕ, (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0)
                /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
              = (if c ∣ e then (Nat.totient c : ℝ)
                    /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) else 0) := by
            intro e
            by_cases hce : c ∣ e
            · rw [if_pos (And.intro hcd hce), if_pos hce]
            · rw [if_neg (fun h3 => hce h3.2), if_neg hce, zero_div]
          have hpt2 : ∀ e : ℕ, (Nat.totient c : ℝ)
                /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
              = ((Nat.totient c : ℝ)/((d:ℝ)*(Nat.totient d : ℝ))) *
                  (1/((e:ℝ)*(Nat.totient e : ℝ))) := by
            intro e
            by_cases he0 : e = 0
            · subst he0
              simp
            · field_simp
          rw [Finset.sum_congr rfl (fun e _ => hconv e), ← Finset.sum_filter
            (fun e => c ∣ e)
              (fun e => (Nat.totient c : ℝ)/(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))),
            Finset.sum_congr rfl (fun e _ => hpt2 e), ← Finset.mul_sum,
            mul_comm ((Nat.totient c : ℝ)/((d:ℝ)*(Nat.totient d : ℝ)))
              (∑ e ∈ (Finset.Icc 1 N).filter (fun e => c ∣ e), 1/((e:ℝ)*(Nat.totient e : ℝ)))]
        · rw [if_neg hcd]
          refine Finset.sum_eq_zero (fun e he => ?_)
          by_cases hce : c ∣ e
          · rw [if_neg (fun h3 => hcd h3.1), zero_div]
          · rw [if_neg (fun h3 => hcd h3.1), zero_div]
      rw [Finset.sum_congr rfl (fun d hd => hinner d hd), ← Finset.sum_filter
        (fun d => c ∣ d) (fun d => (∑ e ∈ (Finset.Icc 1 N).filter (fun e => c ∣ e),
            1/((e:ℝ)*(Nat.totient e : ℝ))) * ((Nat.totient c : ℝ)/((d:ℝ)*(Nat.totient d : ℝ)))),
        ← Finset.mul_sum]
      have hpt3 : ∀ d : ℕ, ((Nat.totient c : ℝ)/((d:ℝ)*(Nat.totient d : ℝ)))
            = (Nat.totient c : ℝ) * (1/((d:ℝ)*(Nat.totient d : ℝ))) := by
        intro d
        by_cases hd0 : d = 0
        · subst hd0
          simp
        · field_simp
      simp only [hpt3]
      rw [← Finset.mul_sum]
      ring
    -- 3. 主链
    calc (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
        = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            ((Nat.gcd d e : ℝ))/(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => ?_))
          exact hgcd d hd e he
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            ∑ c ∈ Finset.Icc 1 N,
              (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0)
                /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => ?_))
          rw [hgcdsum d hd e he, Finset.sum_div]
      _ = ∑ c ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0)
              /(((d:ℝ)*(e:ℝ))*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          refine (Finset.sum_congr rfl (fun d _ => Finset.sum_comm)).trans Finset.sum_comm
      _ = ∑ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) *
            (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d),
                1/((d:ℝ)*(Nat.totient d : ℝ)))^2 := by
          refine Finset.sum_congr rfl (fun c hc => hcstep c hc)
      _ ≤ ∑ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) *
            (4/((c:ℝ)*(Nat.totient c : ℝ)))^2 := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
          have hS := tb_inner_cbound N c hc1
          have hs0 : (0:ℝ) ≤ (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d),
                1/((d:ℝ)*(Nat.totient d : ℝ))) := by
            refine Finset.sum_nonneg (fun d hd => ?_)
            positivity
          have hB0 : (0:ℝ) ≤ 4/((c:ℝ)*(Nat.totient c : ℝ)) := by
            refine div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg c) ?_)
            exact Nat.cast_nonneg (Nat.totient c)
          have hSS : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d),
                1/((d:ℝ)*(Nat.totient d : ℝ)))^2
              ≤ (4/((c:ℝ)*(Nat.totient c : ℝ)))^2 := by
            rw [pow_two, pow_two]
            exact le_trans (mul_le_mul_of_nonneg_right hS hs0)
              (mul_le_mul_of_nonneg_left hS hB0)
          have hφpos : (0:ℝ) < Nat.totient c := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          exact mul_le_mul_of_nonneg_left hSS (le_of_lt hφpos)
      _ = 16 * ∑ c ∈ Finset.Icc 1 N, 1/(((c:ℝ)^2)*(Nat.totient c : ℝ)) := by
          have hpt : ∀ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) *
              (4/((c:ℝ)*(Nat.totient c : ℝ)))^2
              = 16 * (1/(((c:ℝ)^2)*(Nat.totient c : ℝ))) := by
            intro c hc
            have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
            have hφc0 : (0:ℝ) < Nat.totient c := by
              exact_mod_cast Nat.totient_pos.mpr (by omega)
            have hc0 : (0:ℝ) < (c:ℝ) := Nat.cast_pos.mpr (by omega)
            field_simp
            try ring
          rw [Finset.mul_sum, Finset.sum_congr rfl (fun c hc => hpt c hc)]
      _ ≤ 16 * ∑ c ∈ Finset.Icc 1 N, 2^(c.primeFactors.card)/((c:ℝ)^3) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c hc => ?_)) (by norm_num)
          have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
          have hφc0 : (0:ℝ) < Nat.totient c := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hc0 : (0:ℝ) < (c:ℝ) := Nat.cast_pos.mpr (by omega)
          have hq := tb_totient_quotient_le_two_pow c (by omega)
          have hkey : (c:ℝ) ≤ 2^(c.primeFactors.card) * (Nat.totient c : ℝ) := by
            rwa [div_le_iff₀ hφc0] at hq
          have hb : (0:ℝ) < ((c:ℝ)^2)*(Nat.totient c : ℝ) :=
            mul_pos (pow_pos hc0 2) hφc0
          have hd : (0:ℝ) < (c:ℝ)^3 := pow_pos hc0 3
          rw [div_le_div_iff₀ hb hd, one_mul]
          calc (c:ℝ)^3 = ((c:ℝ)^2)*(c:ℝ) := by ring
            _ ≤ ((c:ℝ)^2)*(2^(c.primeFactors.card)*(Nat.totient c : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hkey (sq_nonneg (c:ℝ))
            _ = 2^(c.primeFactors.card)*(((c:ℝ)^2)*(Nat.totient c : ℝ)) := by ring
      _ ≤ 16 * (9/4) := by
          exact mul_le_mul_of_nonneg_left (tb_sum_two_pow_omega_div_cube N) (by norm_num)
      _ = 36 := by norm_num

set_option maxHeartbeats 10000000 in
/-- **主定理**：`T(N) = Σ_{m≤N} m/φ(m)² ≤ 36·(1+ln N)`。 -/
theorem tb_sum_totient_sq_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (m:ℝ)/((Nat.totient m : ℝ)^2)) ≤ 36 * (1 + Real.log N) := by
  classical
  by_cases hN1 : 1 ≤ N
  case neg =>
    have hN0 : N = 0 := by omega
    subst hN0
    have hE : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    norm_num [Real.log_zero]
  ·
    -- 0. 逐点恒等式：m/φ(m)² = (1/m)·(Σ_{d∣m, sqfree} 1/φ(d))²
    have hpt : ∀ m ∈ Finset.Icc 1 N, (m:ℝ)/((Nat.totient m : ℝ)^2)
        = (1/(m:ℝ)) * ((∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))^2) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : m ≠ 0 := by omega
      have hm0r : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hφ0 : (Nat.totient m : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr (by omega))
      rw [tb_sum_inv_totient_eq_real m hm0]
      field_simp
    -- 1. 平方展开 + 双重指示函数化（乘积形式）
    have hind : ∀ m ∈ Finset.Icc 1 N,
        (1/(m:ℝ)) * ((∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))^2)
        = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hu : (∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))
          = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) :=
        tb_sum_divsf_indicator m hm1 hmN (fun d => (1:ℝ)/(Nat.totient d : ℝ))
      rw [hu, pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
    -- 2. 内层和：固定 d,e，对 m 求和 ≤ (1+ln N)/(lcm·φd·φe)
    have hinner : ∀ d ∈ Finset.Icc 1 N, ∀ e ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.Icc 1 N, (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)))
          ≤ (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
      intro d hd e he
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hlc1 : 1 ≤ Nat.lcm d e := by
        have h := Nat.lcm_pos (by omega : (0:ℕ) < d) (by omega : (0:ℕ) < e)
        omega
      have hlcpos : (0:ℝ) < Nat.lcm d e := by
        exact_mod_cast Nat.lcm_pos (by omega : (0:ℕ) < d) (by omega : (0:ℕ) < e)
      have hφdpos : (0:ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hφepos : (0:ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hlc0 : (Nat.lcm d e : ℝ) ≠ 0 := ne_of_gt hlcpos
      have hφd0 : (Nat.totient d : ℝ) ≠ 0 := ne_of_gt hφdpos
      have hφe0 : (Nat.totient e : ℝ) ≠ 0 := ne_of_gt hφepos
      have hdenpos : (0:ℝ) < (Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ) :=
        mul_pos (mul_pos hlcpos hφdpos) hφepos
      by_cases hsf : Squarefree d ∧ Squarefree e
      · -- 正情形：化为 lcm 倍数上的调和和
        have hpt2 : ∀ m : ℕ, (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0))
            = (if d ∣ m ∧ e ∣ m then (1/(m:ℝ)) *
                (((1:ℝ)/(Nat.totient d : ℝ)) * ((1:ℝ)/(Nat.totient e : ℝ))) else 0) := by
          intro m
          by_cases hdm : d ∣ m <;> by_cases hem : e ∣ m <;> simp [hdm, hem, hsf.1, hsf.2]
        rw [Finset.sum_congr rfl (fun m _ => hpt2 m), ← Finset.sum_filter, ← Finset.sum_mul]
        have hfil : (Finset.Icc 1 N).filter (fun m => d ∣ m ∧ e ∣ m)
            = (Finset.Icc 1 N).filter (fun m => Nat.lcm d e ∣ m) := by
          refine Finset.filter_congr (fun m _ => ?_)
          constructor
          · intro h; exact Nat.lcm_dvd h.1 h.2
          · intro h
            exact ⟨Nat.dvd_trans (Nat.dvd_lcm_left d e) h, Nat.dvd_trans (Nat.dvd_lcm_right d e) h⟩
        rw [hfil, tb_sum_multiples (Nat.lcm d e) hlc1 N (fun m => 1/(m:ℝ))]
        have hsplit2 : (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), 1/((Nat.lcm d e * j : ℕ):ℝ))
            = (1/(Nat.lcm d e : ℝ)) * (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j) := by
          have hpt3 : ∀ j ∈ Finset.Icc 1 (N / Nat.lcm d e),
              1/((Nat.lcm d e * j : ℕ):ℝ) = (1/(Nat.lcm d e : ℝ)) * ((1:ℝ)/j) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj0 : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_mul]
            field_simp
          rw [Finset.sum_congr rfl (fun j hj => hpt3 j hj), ← Finset.mul_sum]
        rw [hsplit2]
        have hc : ((1:ℝ)/(Nat.totient d : ℝ)) * ((1:ℝ)/(Nat.totient e : ℝ))
            = 1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by field_simp
        rw [hc]
        have hH : (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j) ≤ 1 + Real.log N := by
          rcases Nat.eq_zero_or_pos (N / Nat.lcm d e) with h0 | hp
          · rw [h0]
            have hz : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hz, Finset.sum_empty]
            have hln : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
            linarith
          · have h1 := tb_harmonic (N / Nat.lcm d e)
            have hdivle : ((N / Nat.lcm d e : ℕ):ℝ) ≤ (N:ℝ) := by
              exact_mod_cast Nat.div_le_self N (Nat.lcm d e)
            have hlogle : Real.log ((N / Nat.lcm d e : ℕ):ℝ) ≤ Real.log N := by
              exact Real.log_le_log (by exact_mod_cast hp) hdivle
            linarith
        have hre : ((1:ℝ)/(Nat.lcm d e : ℝ) * (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j))
              * (1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
            = (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j)
              / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          field_simp
        rw [hre]
        exact (div_le_div_iff₀ hdenpos hdenpos).mpr
          (mul_le_mul_of_nonneg_right hH (le_of_lt hdenpos))
      · -- hsf 失败：每项为 0
        have hzero : ∀ m : ℕ, (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) = 0 := by
          intro m
          by_cases h1 : d ∣ m ∧ Squarefree d
          · rcases not_and_or.mp hsf with h | h
            · exact absurd h1.2 h
            · rw [if_pos h1, if_neg (fun hc => h hc.2)]
              ring
          · rw [if_neg h1]
            ring
        rw [Finset.sum_congr rfl (fun m _ => hzero m), Finset.sum_const_zero]
        have hln : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
        exact div_nonneg (by linarith) (le_of_lt hdenpos)
    -- 3. 主链：换序 + 内层界 + 36 界
    calc (∑ m ∈ Finset.Icc 1 N, (m:ℝ)/((Nat.totient m : ℝ)^2))
        = ∑ m ∈ Finset.Icc 1 N, (1/(m:ℝ)) * ((∑ d ∈ m.divisors.filter (Squarefree ·),
              (1:ℝ)/(Nat.totient d : ℝ))^2) := by
          exact Finset.sum_congr rfl (fun m hm => hpt m hm)
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
          exact Finset.sum_congr rfl (fun m hm => hind m hm)
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
          exact Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          refine Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => ?_))
          exact hinner d hd e he
      _ = (1+Real.log N) * ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          have hterm : ∀ d e : ℕ, ((1+Real.log N)
                / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
              = (1+Real.log N) * (1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) := by
            intro d e
            rw [mul_one_div]
          rw [Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => hterm d e))]
          simp only [Finset.mul_sum]
      _ ≤ (1+Real.log N) * 36 := by
          have hln0 : (0:ℝ) ≤ 1 + Real.log N := by
            have h := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN1)
            linarith
          exact mul_le_mul_of_nonneg_left (tb_lcm_totient_sum_le N) hln0
      _ = 36 * (1 + Real.log N) := by ring

end TotientSquareSum

/-! ### Σ_{g|n} g/φ(g) = Π_{p|n} (2p-1)/(p-1)：hlow 小除子加权和的输入 -/

section DivisorSumTotient

open Nat

/-! ### Σ_{g|n} g/φ(g) = Π_{p|n} (2p-1)/(p-1)（squarefree n）-/

open Nat

/-- 素数乘法的除子分解：`p ∤ m` 时 `(p*m)` 的除子是 `m` 的除子与 `p·(m 的除子)` 的并。 -/
theorem divisors_prime_mul_union {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    (p * m).divisors = m.divisors ∪ Finset.image (fun d => p * d) m.divisors := by
  apply Finset.ext
  intro g
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  have hp0 : p ≠ 0 := hp.ne_zero
  constructor
  · rintro ⟨hg, _⟩
    by_cases hpg : p ∣ g
    · right
      refine ⟨g / p, ⟨?_, hm⟩, Nat.mul_div_cancel' hpg⟩
      have h1 : p * (g / p) ∣ p * m := by rw [Nat.mul_div_cancel' hpg]; exact hg
      obtain ⟨c, hc⟩ := h1
      exact Dvd.intro c (mul_left_cancel₀ hp0 (by rw [hc]; ring))
    · left
      refine ⟨?_, hm⟩
      have hcop : p.Coprime g := hp.coprime_iff_not_dvd.mpr hpg
      exact (Nat.Coprime.dvd_mul_left hcop.symm).mp hg
  · rintro (⟨hg, _⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨hg.mul_left p, mul_ne_zero hp0 hm⟩
    · exact ⟨Nat.mul_dvd_mul_left p hd.1, mul_ne_zero hp0 hm⟩

/-- 强归纳主体。 -/
private theorem sum_div_totient_eq_prod_aux (n : ℕ)
    (ih : ∀ k, k < n → Squarefree k →
      (∑ g ∈ k.divisors, (g:ℝ)/(Nat.totient g : ℝ))
        = ∏ q ∈ k.primeFactors, ((2:ℝ)*q - 1)/((q:ℝ) - 1))
    (hn : Squarefree n) :
    (∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ))
      = ∏ q ∈ n.primeFactors, ((2:ℝ)*q - 1)/((q:ℝ) - 1) := by
  classical
  rcases Nat.lt_or_ge n 2 with hsmall | hbig
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with h0 | h0
    · subst h0
      have h2 := hn (2 * 2) (Nat.dvd_zero ((2 * 2) * (2 * 2)))
      norm_num [Nat.isUnit_iff] at h2
    · subst h0
      simp [Nat.divisors_one, Nat.primeFactors_one, Nat.totient_one]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    set m := n / p with hmdef
    have hn0 : n ≠ 0 := by omega
    have hp1 : 1 < p := hp.one_lt
    have hmul : p * m = n := Nat.mul_div_cancel' hpn
    have hplt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
    have hmn : m ∣ n := ⟨p, by rw [Nat.mul_comm, hmul]⟩
    have hmsf : Squarefree m := hn.squarefree_of_dvd hmn
    have hp2 : ¬ p * p ∣ n := fun hc => Nat.squarefree_iff_prime_squarefree.mp hn p hp hc
    have hpm : ¬ p ∣ m := by
      intro hc
      obtain ⟨c, hc2⟩ := hc
      refine hp2 (Dvd.intro c ?_)
      have h1 : p * m = p * p * c := by rw [hc2]; ring
      rw [hmul] at h1
      exact h1.symm
    have hpn' : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
    have hne0 : m ≠ 0 := ne_of_gt (Nat.div_pos hpn' (by omega))
    have hp2r : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    have hp1r : ((p:ℝ) - 1) ≠ 0 := by linarith
    -- 除子分解与和的拆分
    have hdiv : n.divisors = m.divisors ∪ Finset.image (fun d => p * d) m.divisors := by
      rw [← hmul]
      exact divisors_prime_mul_union hp hne0 hpm
    have hdisj : Disjoint m.divisors (Finset.image (fun d => p * d) m.divisors) := by
      refine Finset.disjoint_right.mpr (fun x hx hmem => ?_)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      have hx1 : p * d ∣ m := (Nat.mem_divisors.mp hmem).1
      exact hpm (Nat.dvd_trans (Dvd.intro d rfl) hx1)
    have hinj : ∀ x ∈ m.divisors, ∀ y ∈ m.divisors, p * x = p * y → x = y :=
      fun x _ y _ h => mul_left_cancel₀ hp.ne_zero h
    have hsum : (∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ))
        = (∑ d ∈ m.divisors, (d:ℝ)/(Nat.totient d : ℝ))
          + (∑ d ∈ m.divisors, ((p*d:ℕ):ℝ)/(Nat.totient (p*d) : ℝ)) := by
      rw [hdiv, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hreindex : (∑ d ∈ m.divisors, ((p*d:ℕ):ℝ)/(Nat.totient (p*d) : ℝ))
        = ((p:ℝ)/(Nat.totient p : ℝ)) * (∑ d ∈ m.divisors, (d:ℝ)/(Nat.totient d : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd1 : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := fun h0 => hne0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hd1))
      have hφd0 : (Nat.totient d : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr (by omega))
      have hφp0 : (Nat.totient p : ℝ) ≠ 0 := by
        have h : (0:ℕ) < Nat.totient p := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hp.ne_zero)
        exact_mod_cast ne_of_gt h
      have hcop : p.Coprime d := by
        refine hp.coprime_iff_not_dvd.mpr (fun hc => hpm ?_)
        exact Nat.dvd_trans hc hd1
      have hφn : Nat.totient (p * d) = Nat.totient p * Nat.totient d := Nat.totient_mul hcop
      rw [hφn, Nat.cast_mul, _root_.div_mul_div_comm, Nat.cast_mul]
    have hstep2 : (∑ d ∈ m.divisors, (d:ℝ)/(Nat.totient d : ℝ))
          + (∑ d ∈ m.divisors, ((p*d:ℕ):ℝ)/(Nat.totient (p*d) : ℝ))
        = (((2:ℝ)*p - 1)/((p:ℝ)-1)) * (∑ d ∈ m.divisors, (d:ℝ)/(Nat.totient d : ℝ)) := by
      rw [hreindex]
      have hφp : ((Nat.totient p : ℕ) : ℝ) = (p:ℝ) - 1 := by
        have h1 : (Nat.totient p : ℕ) = p - 1 := Nat.totient_prime hp
        rw [h1, Nat.cast_sub (show (1:ℕ) ≤ p by omega)]
        norm_num
      rw [hφp]
      field_simp
      ring
    -- 素因子集合与乘积拆分
    have hpf : n.primeFactors = insert p m.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hp.ne_zero hne0, Nat.Prime.primeFactors hp,
        Finset.singleton_union]
    have hpnotmem : p ∉ m.primeFactors := by
      rw [Nat.mem_primeFactors_of_ne_zero hne0]
      exact fun hc => hpm hc.2
    calc (∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ))
        = (∑ d ∈ m.divisors, (d:ℝ)/(Nat.totient d : ℝ))
            + (∑ d ∈ m.divisors, ((p*d:ℕ):ℝ)/(Nat.totient (p*d) : ℝ)) := hsum
      _ = (((2:ℝ)*p - 1)/((p:ℝ)-1)) * (∑ d ∈ m.divisors, (d:ℝ)/(Nat.totient d : ℝ)) := hstep2
      _ = (((2:ℝ)*p - 1)/((p:ℝ)-1)) *
            (∏ q ∈ m.primeFactors, ((2:ℝ)*q - 1)/((q:ℝ)-1)) := by
          rw [ih m hplt hmsf]
      _ = ∏ q ∈ n.primeFactors, ((2:ℝ)*q - 1)/((q:ℝ)-1) := by
          rw [hpf, Finset.prod_insert hpnotmem]

/-- **平方自由除子和恒等式**：`Σ_{g∣n} g/φ(g) = Π_{p∣n} (2p−1)/(p−1)`。 -/
theorem sum_div_totient_eq_prod (n : ℕ) (hn : Squarefree n) :
    (∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ))
      = ∏ q ∈ n.primeFactors, ((2:ℝ)*q - 1)/((q:ℝ) - 1) := by
  exact Nat.strong_induction_on (motive := fun k => Squarefree k →
    (∑ g ∈ k.divisors, (g:ℝ)/(Nat.totient g : ℝ))
      = ∏ q ∈ k.primeFactors, ((2:ℝ)*q - 1)/((q:ℝ) - 1)) n
    (fun k ih => sum_div_totient_eq_prod_aux k ih) hn

/-- 推论：平方自由 `n` 的除子和 `Σ_{g∣n} g/φ(g) ≤ 3^ω(n)`。 -/
theorem sum_div_totient_le_three_pow (n : ℕ) (hn : Squarefree n) :
    (∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ)) ≤ (3:ℝ)^(n.primeFactors.card) := by
  rw [sum_div_totient_eq_prod n hn, ← Finset.prod_const]
  refine tb_prod_le_prod _ _ _ (fun q hq => ?_) (fun q hq => ?_)
  · have hq2 : (2:ℕ) ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hp2r : (2:ℝ) ≤ (q:ℝ) := Nat.cast_le.mpr hq2
    exact div_nonneg (by linarith) (by linarith)
  · have hq2 : (2:ℕ) ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hp2r : (2:ℝ) ≤ (q:ℝ) := Nat.cast_le.mpr hq2
    rw [div_le_iff₀ (by linarith)]
    linarith

end DivisorSumTotient


section DivisorSumTotientGeneral

open Nat ArithmeticFunction

/-! ### 一般除子和恒等式：Σ_{g|n} g/φ(g) = Π_{p^k‖n} (1 + k·p/(p-1))

`hlow` 小除子加权和需要的 `D_full(n) := Σ_{g|n} g/φ(g)` 的**精确**公式。
注意它对含素数幂的 n 与 squarefree 情形不同：p^a‖n 的因子是 `1 + a·p/(p-1)`，
而非 `(2p-1)/(p-1)`。证明走 Dirichlet 卷积：`g ↦ g/φ(g)` 乘性，
故 `Fdiv = totQuot * ζ` 乘性，再用 `multiplicative_factorization` 归到素数幂。 -/

/-- `g ↦ g/φ(g)` viewed as an arithmetic function, so that the divisor sum
`Σ_{g|n} g/φ(g)` is the Dirichlet product with `ζ` and hence multiplicative. -/
noncomputable def totQuot : ArithmeticFunction ℝ :=
  ⟨fun g => (g:ℝ)/(Nat.totient g : ℝ), by
    rw [Nat.totient_zero]; exact zero_div _⟩

@[simp] lemma totQuot_apply (g : ℕ) : totQuot g = (g:ℝ)/(Nat.totient g : ℝ) := rfl

lemma totQuot_isMult : totQuot.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [totQuot, Nat.totient_one], ?_⟩
  intro m n hm0 hn0 hcop
  have hφm : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_eq_zero.not.mpr hm0)
  have hφn : (Nat.totient n : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_eq_zero.not.mpr hn0)
  show ((m*n:ℕ):ℝ)/(Nat.totient (m*n):ℝ)
      = ((m:ℝ)/(Nat.totient m:ℝ)) * ((n:ℝ)/(Nat.totient n:ℝ))
  rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
  field_simp

/-- The divisor sum `Σ_{g|n} g/φ(g)` as an arithmetic function. -/
noncomputable def Fdiv : ArithmeticFunction ℝ := totQuot * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

lemma Fdiv_isMult : Fdiv.IsMultiplicative :=
  totQuot_isMult.mul ArithmeticFunction.isMultiplicative_zeta.natCast

lemma Fdiv_apply (n : ℕ) : Fdiv n = ∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ) := by
  rw [Fdiv, coe_mul_zeta_apply]
  simp

/-- Key prime-power evaluation: `p^(m+1)/φ(p^(m+1)) = p/(p-1)`. -/
lemma tot_quot_prime_pow_succ (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ((p^(m+1):ℕ):ℝ)/(Nat.totient (p^(m+1)):ℝ) = (p:ℝ)/((p:ℝ)-1) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hpm : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : ((p:ℝ)-1) ≠ 0 := by linarith
  rw [Nat.totient_prime_pow_succ hp m, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hpmn : ((p:ℝ)^m) ≠ 0 := pow_ne_zero _ hpm
  rw [pow_succ]
  field_simp

lemma Fdiv_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Fdiv (p^k) = 1 + (k:ℝ)*(p:ℝ)/((p:ℝ)-1) := by
  rw [Fdiv_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  have h0 : ((p^0:ℕ):ℝ)/(Nat.totient (p^0):ℝ) = 1 := by simp
  have hsum : ∑ x ∈ Finset.range k, ((p^(x+1):ℕ):ℝ)/(Nat.totient (p^(x+1)):ℝ)
            = (k:ℝ)*((p:ℝ)/((p:ℝ)-1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, tot_quot_prime_pow_succ p hp k]
        push_cast
        ring
  rw [h0, hsum]
  ring

/-- **一般除子和恒等式**：对 `n ≠ 0`，
`Σ_{g|n} g/φ(g) = Π_{p^k‖n} (1 + k·p/(p-1))`。
特别地，含素数幂时不能再用 squarefree 的 `(2p-1)/(p-1)`。 -/
theorem sum_div_totient_eq_prod_general (n : ℕ) (hn : n ≠ 0) :
    (∑ g ∈ n.divisors, (g:ℝ)/(Nat.totient g : ℝ))
      = n.factorization.prod fun p k => (1 + (k:ℝ)*(p:ℝ)/((p:ℝ)-1)) := by
  have h1 : Fdiv n = n.factorization.prod (fun p k => Fdiv (p^k)) :=
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization Fdiv Fdiv_isMult hn
  have h2 : n.factorization.prod (fun p k => Fdiv (p^k))
          = n.factorization.prod (fun p k => (1 + (k:ℝ)*(p:ℝ)/((p:ℝ)-1))) := by
    simp only [Finsupp.prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    exact Fdiv_prime_pow p (Nat.prime_of_mem_primeFactors ((Nat.support_factorization n) ▸ hp)) _
  rw [← Fdiv_apply, h1, h2]

end DivisorSumTotientGeneral

section DivisorPairing

open Nat

/-! ### 除子配对：τ(n) ≤ 2·#{d | n : d² ≤ n}

Sawin 型除子计数纲领的第 1 步。对合 `d ↦ n/d` 把 `n.divisors` 中 `d² < n` 的
除子与 `n/d > √n` 的除子一一对应，故两半数量相等，从而
`τ(n) = #{d² < n} + #{d² > n} + #{d² = n} ≤ 2·#{d² ≤ n}`。
这是把除子计数归约到小除子计数的基础配对工具。 -/

theorem tau_le_two_mul_sqrt_count (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2 * (n.divisors.filter (fun d => d * d ≤ n)).card := by
  classical
  set D : Finset ℕ := n.divisors with hDdef
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  -- membership helpers
  have hDmem : ∀ d, d ∈ D ↔ (d ∣ n ∧ 0 < d) := by
    intro d
    rw [hDdef, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.1, Nat.pos_of_dvd_of_pos h.1 hnpos⟩, fun h => ⟨h.1, hn⟩⟩
  have hinD : ∀ d ∈ D, n / d ∈ D := by
    intro d hd
    have hdvd : d ∣ n := ((hDmem d).mp hd).1
    have hdpos : 0 < d := ((hDmem d).mp hd).2
    have h1 : n / d * d = n := Nat.div_mul_cancel hdvd
    have hposnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
    exact (hDmem (n / d)).mpr ⟨⟨d, h1.symm⟩, hposnd⟩
  have hmul : ∀ d ∈ D, d * (n / d) = n := by
    intro d hd
    have h1 : n / d * d = n := Nat.div_mul_cancel (((hDmem d).mp hd).1)
    rw [Nat.mul_comm d (n / d)]
    exact h1
  have hself : ∀ d ∈ D, n / (n / d) = d := by
    intro d hd
    have h2 : d * (n / d) = n := hmul d hd
    have hposnd : 0 < n / d := ((hDmem (n / d)).mp (hinD d hd)).2
    exact Nat.div_eq_of_eq_mul_left hposnd h2.symm
  -- key equivalences
  have hlt : ∀ d ∈ D, d * d < n ↔ d < n / d := by
    intro d hd
    have hpos : 0 < d := ((hDmem d).mp hd).2
    have hm : d * (n / d) = n := hmul d hd
    constructor
    · intro h
      have h2 : d * d < d * (n / d) := by rw [hm]; exact h
      rwa [Nat.mul_lt_mul_left hpos] at h2
    · intro h
      have h2 : d * d < d * (n / d) := (Nat.mul_lt_mul_left hpos).mpr h
      rwa [hm] at h2
  have hgt : ∀ d ∈ D, n < d * d ↔ n / d < d := by
    intro d hd
    have hpos : 0 < d := ((hDmem d).mp hd).2
    have hm : d * (n / d) = n := hmul d hd
    constructor
    · intro h
      have h2 : d * (n / d) < d * d := by rw [hm]; exact h
      rwa [Nat.mul_lt_mul_left hpos] at h2
    · intro h
      have h2 : d * (n / d) < d * d := (Nat.mul_lt_mul_left hpos).mpr h
      rw [hm] at h2
      exact h2
  set L : Finset ℕ := D.filter (fun d => d * d < n) with hLdef
  set U : Finset ℕ := D.filter (fun d => n < d * d) with hUdef
  set T : Finset ℕ := D.filter (fun d => d * d ≤ n) with hTdef
  have hLmem : ∀ d, d ∈ L ↔ (d ∈ D ∧ d * d < n) := by
    intro d; simp only [hLdef, Finset.mem_filter]
  have hUmem : ∀ d, d ∈ U ↔ (d ∈ D ∧ n < d * d) := by
    intro d; simp only [hUdef, Finset.mem_filter]
  have hTmem : ∀ d, d ∈ T ↔ (d ∈ D ∧ d * d ≤ n) := by
    intro d; simp only [hTdef, Finset.mem_filter]
  -- U is the image of L under d ↦ n/d
  have hUimg : U = L.image (fun d => n / d) := by
    ext u
    constructor
    · intro hu
      have huD : u ∈ D := ((hUmem u).mp hu).1
      have hu2 : n < u * u := ((hUmem u).mp hu).2
      have h1 : n / u < u := (hgt u huD).mp hu2
      have hnuD : n / u ∈ D := hinD u huD
      have h3 : n / u * (n / u) < n := by
        rw [hlt (n / u) hnuD, hself u huD]
        exact h1
      exact Finset.mem_image.mpr ⟨n / u, (hLmem _).mpr ⟨hnuD, h3⟩, hself u huD⟩
    · intro hu
      obtain ⟨d, hdL, hdu⟩ := Finset.mem_image.mp hu
      have hdD : d ∈ D := ((hLmem d).mp hdL).1
      have hd2 : d * d < n := ((hLmem d).mp hdL).2
      have h1 : d < n / d := (hlt d hdD).mp hd2
      have h3 : n < n / d * (n / d) := by
        rw [hgt (n / d) (hinD d hdD), hself d hdD]
        exact h1
      have hdu' : n / d = u := hdu
      rw [← hdu']
      exact (hUmem _).mpr ⟨hinD d hdD, h3⟩
  have hinj : Set.InjOn (fun d : ℕ => n / d) (L : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ h
    rw [Finset.mem_coe] at hd₁ hd₂
    have h1 : d₁ * (n / d₁) = n := hmul d₁ ((hLmem d₁).mp hd₁).1
    have h2 : d₂ * (n / d₂) = n := hmul d₂ ((hLmem d₂).mp hd₂).1
    have hpos : 0 < n / d₂ := ((hDmem (n / d₂)).mp (hinD d₂ ((hLmem d₂).mp hd₂).1)).2
    have h' : n / d₁ = n / d₂ := h
    have h12 : d₁ * (n / d₁) = d₂ * (n / d₂) := h1.trans h2.symm
    rw [h'] at h12
    exact mul_right_cancel₀ (Nat.ne_of_gt hpos) h12
  have hUcard : U.card = L.card := by
    rw [hUimg]
    exact Finset.card_image_of_injOn hinj
  have hLT : L ⊆ T := by
    intro d hd
    exact (hTmem d).mpr ⟨((hLmem d).mp hd).1, le_of_lt ((hLmem d).mp hd).2⟩
  have hDsplit : D = T ∪ U := by
    ext d
    rw [hDmem d, Finset.mem_union, hTmem d, hUmem d, hDmem d]
    by_cases h : d * d ≤ n
    · constructor
      · intro hd
        exact Or.inl ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩)
        · exact hd
        · exact hd
    · constructor
      · intro hd
        exact Or.inr ⟨hd, by omega⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩)
        · exact hd
        · exact hd
  have hdisj : Disjoint T U := by
    refine Finset.disjoint_right.mpr (fun d hdU hdT => ?_)
    have h1 := ((hTmem d).mp hdT).2
    have h2 := ((hUmem d).mp hdU).2
    omega
  have hcard : D.card = T.card + U.card := by
    rw [hDsplit, Finset.card_union_of_disjoint hdisj]
  calc D.card = T.card + U.card := hcard
    _ = T.card + L.card := by rw [hUcard]
    _ ≤ T.card + T.card := by
        have hle : L.card ≤ T.card := Finset.card_le_card hLT
        omega
    _ = 2 * T.card := by ring

end DivisorPairing

section LowWindowSum

open Nat

/-! ### 低窗加权和：素数幂递归 -/

/-- 除子权 `k/φ(k)`. -/
noncomputable def lowWt (k : ℕ) : ℝ := (k:ℝ) / (Nat.totient k : ℝ)

/-- 加权低窗除和 `Σ_{k|n, (k:ℝ)≤X} (k/φ(k))·(1+ln(X/k))`. -/
noncomputable def lowWindowSum (n : ℕ) (X : ℝ) : ℝ :=
  ∑ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
    lowWt k * (1 + Real.log (X / (k:ℝ)))

lemma lowWt_one : lowWt 1 = 1 := by
  simp [lowWt, Nat.totient_one]

lemma lowWt_prime_pow (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : 0 < i) :
    lowWt (p^i) = (p:ℝ)/((p:ℝ)-1) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi
  rw [hj]
  have hpR1 : (p:ℝ) > 1 := by exact_mod_cast hp.one_lt
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have hpj : (p^j:ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero j hp.ne_zero
  have hcast : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := Nat.cast_sub hp.one_lt.le
  unfold lowWt
  rw [Nat.totient_prime_pow_succ hp j, pow_succ]
  push_cast
  rw [hcast]
  field_simp
  try exact div_self hp1

theorem lowWindowSum_prime_pow_mul (p : ℕ) (hp : p.Prime) (a : ℕ) (m : ℕ)
    (hpm : ¬ p ∣ m) (hm : m ≠ 0) (X : ℝ) :
    lowWindowSum (p^a * m) X
      = lowWindowSum m X
        + (p:ℝ)/((p:ℝ)-1) * ∑ j ∈ Finset.range a, lowWindowSum m (X / (p^(j+1) : ℕ)) := by
  classical
  -- divisors of m are nonzero
  have hk0 : ∀ k ∈ m.divisors, k ≠ 0 := by
    intro k hk
    exact fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hk).1))
  -- divisors of m are coprime to every power of p
  have hcop : ∀ (i k : ℕ), k ∈ m.divisors → Nat.Coprime (p^i) k := by
    intro i k hk
    have h1 : ¬ p ∣ k := by
      intro hd; exact hpm (Nat.dvd_trans hd (Nat.mem_divisors.mp hk).1)
    exact (hp.coprime_pow_of_not_dvd h1).symm
  -- divisor decomposition
  have hdecomp : (p^a * m).divisors
      = ((Finset.range (a+1)) ×ˢ m.divisors).image (fun c => p^c.1 * c.2) := by
    rw [Nat.divisors_mul, Nat.divisors_prime_pow hp]
    ext k
    constructor
    · intro hk
      obtain ⟨d, hd, e, he, hde⟩ := Finset.mem_mul.mp hk
      obtain ⟨j, hj, hdj⟩ := Finset.mem_map.mp hd
      have hdj' : p^j = d := hdj
      refine Finset.mem_image.mpr ⟨(j, e), Finset.mem_product.mpr ⟨hj, he⟩, ?_⟩
      show p^j * e = k
      rw [hdj']
      exact hde
    · intro hk
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hk
      obtain ⟨j, e⟩ := c
      have hc' : j ∈ Finset.range (a+1) ∧ e ∈ m.divisors := Finset.mem_product.mp hc
      have hce' : p^j * e = k := hce
      exact Finset.mem_mul.mpr ⟨p^j, Finset.mem_map.mpr ⟨j, hc'.1, rfl⟩, e, hc'.2, hce'⟩
  -- injectivity of (j, k) ↦ p^j * k on the product
  set S : Finset (ℕ × ℕ) := (Finset.range (a+1)) ×ˢ m.divisors with hSdef
  have hinj : Set.InjOn (fun c : ℕ × ℕ => p^c.1 * c.2) (S : Set (ℕ × ℕ)) := by
    intro c1 hc1 c2 hc2 heq
    obtain ⟨j, k⟩ := c1
    obtain ⟨j', k'⟩ := c2
    have h1 : j ∈ Finset.range (a+1) ∧ k ∈ m.divisors := Finset.mem_product.mp hc1
    have h3 : j' ∈ Finset.range (a+1) ∧ k' ∈ m.divisors := Finset.mem_product.mp hc2
    have hkm : k ∣ m := (Nat.mem_divisors.mp h1.2).1
    have hkm' : k' ∣ m := (Nat.mem_divisors.mp h3.2).1
    rcases le_total j j' with hle | hlt
    · have heq' : p^j * k = p^j' * k' := heq
      have hjeq : j' = j + (j' - j) := (Nat.add_sub_cancel' hle).symm
      rw [hjeq, Nat.pow_add, Nat.mul_assoc] at heq'
      have hsplit : k = p^(j' - j) * k' := mul_left_cancel₀ (pow_ne_zero j hp.ne_zero) heq'
      by_contra hne
      have hjne : j ≠ j' := by
        intro h
        subst h
        have hkk : k = k' := by rw [hsplit, Nat.sub_self, pow_zero, one_mul]
        exact hne (by rw [hkk])
      have hjlt : j < j' := lt_of_le_of_ne hle hjne
      have hpk : p ∣ k := by
        have h1 : p ∣ p^(j' - j) := dvd_pow_self p (by omega)
        refine Nat.dvd_trans h1 ?_
        rw [hsplit]
        exact Nat.dvd_mul_right _ k'
      exact hpm (Nat.dvd_trans hpk hkm)
    · have heq' : p^j' * k' = p^j * k := heq.symm
      have hjeq : j = j' + (j - j') := (Nat.add_sub_cancel' hlt).symm
      rw [hjeq, Nat.pow_add, Nat.mul_assoc] at heq'
      have hsplit : k' = p^(j - j') * k := mul_left_cancel₀ (pow_ne_zero j' hp.ne_zero) heq'
      by_contra hne
      have hjne : j' ≠ j := by
        intro h
        subst h
        have hkk : k' = k := by rw [hsplit, Nat.sub_self, pow_zero, one_mul]
        exact hne (by rw [hkk])
      have hjlt : j' < j := lt_of_le_of_ne hlt hjne
      have hpk : p ∣ k' := by
        have h1 : p ∣ p^(j - j') := dvd_pow_self p (by omega)
        refine Nat.dvd_trans h1 ?_
        rw [hsplit]
        exact Nat.dvd_mul_right _ k
      exact hpm (Nat.dvd_trans hpk hkm')
  -- inner shift lemma
  have hinner : ∀ (j : ℕ), ∑ k ∈ m.divisors,
      (if ((p^j * k : ℕ):ℝ) ≤ X then lowWt (p^j * k) * (1 + Real.log (X / (p^j * k : ℕ))) else 0)
      = lowWt (p^j) * lowWindowSum m (X / (p^j:ℕ)) := by
    intro j
    have hpjpos : 0 < ((p^j:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero j hp.ne_zero)
    have hshift : ∀ k ∈ m.divisors,
        (((p^j * k : ℕ):ℝ) ≤ X ↔ (k:ℝ) ≤ X / (p^j:ℕ)) := by
      intro k _
      rw [le_div_iff₀ hpjpos]
      push_cast
      rw [mul_comm (k:ℝ) (p^j:ℝ)]
    have hwmul : ∀ k ∈ m.divisors, lowWt (p^j * k) = lowWt (p^j) * lowWt k := by
      intro k hk
      have hkne : k ≠ 0 := hk0 k hk
      have hφk : (Nat.totient k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_eq_zero.not.mpr hkne)
      have hφpj : (Nat.totient (p^j) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_eq_zero.not.mpr (pow_ne_zero j hp.ne_zero))
      unfold lowWt
      rw [Nat.totient_mul (hcop j k hk)]
      push_cast
      field_simp
    have hlog : ∀ k ∈ m.divisors,
        X / (p^j * k : ℕ) = (X / (p^j:ℕ)) / (k:ℝ) := by
      intro k _
      push_cast
      field_simp
    calc ∑ k ∈ m.divisors, (if ((p^j * k : ℕ):ℝ) ≤ X then lowWt (p^j * k) * (1 + Real.log (X / (p^j * k : ℕ))) else 0)
        = lowWt (p^j) * ∑ k ∈ m.divisors, (if (k:ℝ) ≤ X / (p^j:ℕ) then lowWt k * (1 + Real.log ((X / (p^j:ℕ)) / k)) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          by_cases h : (k:ℝ) ≤ X / (p^j:ℕ)
          · rw [if_pos ((hshift k hk).mpr h), if_pos h, hwmul k hk, hlog k hk]
            ring
          · rw [if_neg (fun hc => h ((hshift k hk).mp hc)), if_neg h]
            ring
      _ = lowWt (p^j) * lowWindowSum m (X / (p^j:ℕ)) := by
          congr 1
          rw [← Finset.sum_filter]
          rfl
  -- main computation
  unfold lowWindowSum
  rw [hdecomp, Finset.sum_filter, Finset.sum_image hinj, Finset.sum_product]
  simp only []
  calc ∑ j ∈ Finset.range (a+1), ∑ k ∈ m.divisors,
        (if ((p^j * k : ℕ):ℝ) ≤ X then lowWt (p^j * k) * (1 + Real.log (X / (p^j * k : ℕ))) else 0)
      = ∑ j ∈ Finset.range (a+1), lowWt (p^j) * lowWindowSum m (X / (p^j:ℕ)) :=
          Finset.sum_congr rfl (fun j _ => hinner j)
    _ = ∑ j ∈ Finset.range a, lowWt (p^(j+1)) * lowWindowSum m (X / (p^(j+1):ℕ))
          + lowWt (p^0) * lowWindowSum m (X / (p^0:ℕ)) := Finset.sum_range_succ' _ a
    _ = (p:ℝ)/((p:ℝ)-1) * ∑ j ∈ Finset.range a, lowWindowSum m (X / (p^(j+1) : ℕ))
          + lowWindowSum m X := by
          have hsum : ∑ j ∈ Finset.range a, lowWt (p^(j+1)) * lowWindowSum m (X / (p^(j+1):ℕ))
              = (p:ℝ)/((p:ℝ)-1) * ∑ j ∈ Finset.range a, lowWindowSum m (X / (p^(j+1) : ℕ)) := by
            refine Eq.trans (Finset.sum_congr rfl (fun j hj => by
              rw [lowWt_prime_pow p hp (j+1) (Nat.succ_pos j)])) ?_
            rw [← Finset.mul_sum]
          have h1 : lowWt (p^0) * lowWindowSum m (X / (p^0 : ℕ)) = lowWindowSum m X := by
            simp [lowWt_one]
          rw [hsum, h1, add_comm]
    _ = lowWindowSum m X
          + (p:ℝ)/((p:ℝ)-1) * ∑ j ∈ Finset.range a, lowWindowSum m (X / (p^(j+1) : ℕ)) :=
          add_comm _ _

/-- **低窗势能上界**：`Σ_{k|n, k≤X} (k/φ(k))(1+ln(X/k)) ≤ 2√X·Σ_{k|n} √k/φ(k)`. -/
theorem lowWindowSum_le_two_sqrt (n : ℕ) (hn : n ≠ 0) (X : ℝ) (hX : 0 ≤ X) :
    lowWindowSum n X
      ≤ 2 * Real.sqrt X * ∑ k ∈ n.divisors, (Real.sqrt (k:ℝ) / (Nat.totient k : ℝ)) := by
  have hkpos : ∀ k ∈ n.divisors, 0 < k := by
    intro k hk
    have hk0 : k ≠ 0 := by
      intro h
      exact hn (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hk).1))
    exact Nat.pos_of_ne_zero hk0
  have hterm : ∀ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
      lowWt k * (1 + Real.log (X / (k:ℝ)))
      ≤ 2 * Real.sqrt X * (Real.sqrt (k:ℝ) / (Nat.totient k : ℝ)) := by
    intro k hk
    obtain ⟨hkd, _⟩ := Finset.mem_filter.mp hk
    have hkle : (k:ℝ) ≤ X := (Finset.mem_filter.mp hk).2
    have hk0 : k ≠ 0 := by
      intro h
      exact hn (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hkd).1))
    have hkposR : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
    have hu1 : 1 ≤ X / (k:ℝ) := (one_le_div hkposR).mpr hkle
    have hlog2 : 1 + Real.log (X / (k:ℝ)) ≤ 2 * Real.sqrt (X / (k:ℝ)) := by
      have h1 : Real.log (Real.sqrt (X / (k:ℝ))) ≤ Real.sqrt (X / (k:ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < X / (k:ℝ) by linarith [hu1]))
      rw [Real.log_sqrt (by linarith [hu1])] at h1
      have h2 : 0 ≤ Real.sqrt (X / (k:ℝ)) := Real.sqrt_nonneg _
      linarith
    have hsqrtdiv : Real.sqrt (X / (k:ℝ)) = Real.sqrt X / Real.sqrt (k:ℝ) :=
      Real.sqrt_div hX (k:ℝ)
    calc lowWt k * (1 + Real.log (X / (k:ℝ)))
        ≤ lowWt k * (2 * Real.sqrt (X / (k:ℝ))) :=
          mul_le_mul_of_nonneg_left hlog2 (by unfold lowWt; positivity)
      _ = 2 * Real.sqrt X * (Real.sqrt (k:ℝ) / (Nat.totient k : ℝ)) := by
          unfold lowWt
          rw [hsqrtdiv]
          push_cast
          field_simp
          rw [pow_two, Real.mul_self_sqrt hkposR.le]
          ring
  calc lowWindowSum n X
      = ∑ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
          lowWt k * (1 + Real.log (X / (k:ℝ))) := rfl
    _ ≤ ∑ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
          2 * Real.sqrt X * (Real.sqrt (k:ℝ) / (Nat.totient k : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ n.divisors, 2 * Real.sqrt X * (Real.sqrt (k:ℝ) / (Nat.totient k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => by
            have hi0 : i ≠ 0 := by
              intro h
              exact hn (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hi).1))
            have hφ : (0:ℝ) < Nat.totient i := by
              exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hi0)
            have h1 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
            have h2 : 0 ≤ Real.sqrt (i:ℝ) := Real.sqrt_nonneg i
            exact mul_nonneg (mul_nonneg (by norm_num) h1) (div_nonneg h2 (le_of_lt hφ)))
    _ = 2 * Real.sqrt X * ∑ k ∈ n.divisors, (Real.sqrt (k:ℝ) / (Nat.totient k : ℝ)) := by
          rw [Finset.mul_sum]


/-- `1 + ln t ≤ (4/e^{3/4})·t^{1/4}` 对 `t ≥ 1`（`t = e^3` 处取等）. -/
lemma one_add_log_le_quarter_rpow {t : ℝ} (ht : 1 ≤ t) :
    1 + Real.log t ≤ (4 / Real.exp (3/4 : ℝ)) * t^(1/4 : ℝ) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hs : 0 < t^(1/4 : ℝ) := Real.rpow_pos_of_pos htpos _
  have htan : Real.log (t^(1/4 : ℝ) / Real.exp (3/4 : ℝ))
      ≤ t^(1/4 : ℝ) / Real.exp (3/4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hs (Real.exp_pos _))
  have hlogdiv : Real.log (t^(1/4 : ℝ) / Real.exp (3/4 : ℝ))
      = Real.log (t^(1/4 : ℝ)) - 3/4 := by
    rw [Real.log_div (ne_of_gt hs) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  have hkey : Real.log (t^(1/4 : ℝ)) ≤ t^(1/4 : ℝ) / Real.exp (3/4 : ℝ) - 1/4 := by
    linarith
  have hfinal : 1 + 4 * Real.log (t^(1/4 : ℝ)) ≤ 4 * (t^(1/4 : ℝ) / Real.exp (3/4 : ℝ)) := by
    linarith
  have hbridge : 4 * (t^(1/4 : ℝ) / Real.exp (3/4 : ℝ))
      = 4 / Real.exp (3/4 : ℝ) * t^(1/4 : ℝ) := by ring
  have hlt : Real.log t = 4 * Real.log (t^(1/4 : ℝ)) := by
    rw [Real.log_rpow htpos]
    ring
  rw [hlt]
  linarith

/-- **低窗 1/4-幂势能上界**：`Σ_{k|n, k≤X} (k/φ(k))(1+ln(X/k)) ≤ (4/e^{3/4})·X^{1/4}·Σ_{k|n} k^{3/4}/φ(k)`.
比 `lowWindowSum_le_two_sqrt` 更尖锐的势能族（α=1/4）；用于 hlow 的一致界（配合 n ≥ 2^63 的预算）. -/
theorem lowWindowSum_le_quarter_pow (n : ℕ) (hn : n ≠ 0) (X : ℝ) (hX : 0 ≤ X) :
    lowWindowSum n X
      ≤ (4 / Real.exp (3/4 : ℝ)) * X^(1/4 : ℝ)
        * ∑ k ∈ n.divisors, ((k:ℝ)^(3/4 : ℝ) / (Nat.totient k : ℝ)) := by
  have hkpos : ∀ k ∈ n.divisors, 0 < k := by
    intro k hk
    have hk0 : k ≠ 0 := by
      intro h
      exact hn (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hk).1))
    exact Nat.pos_of_ne_zero hk0
  have hterm : ∀ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
      lowWt k * (1 + Real.log (X / (k:ℝ)))
      ≤ (4 / Real.exp (3/4 : ℝ)) * X^(1/4 : ℝ) * ((k:ℝ)^(3/4 : ℝ) / (Nat.totient k : ℝ)) := by
    intro k hk
    obtain ⟨hkd, _⟩ := Finset.mem_filter.mp hk
    have hkle : (k:ℝ) ≤ X := (Finset.mem_filter.mp hk).2
    have hk0 : k ≠ 0 := by
      intro h
      exact hn (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hkd).1))
    have hkposR : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
    have hφk : (0:ℝ) < Nat.totient k := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hw : 0 ≤ lowWt k := div_nonneg (by exact_mod_cast (Nat.zero_le k)) hφk.le
    have hxpos : 0 < X := lt_of_lt_of_le hkposR hkle
    have h1 : 1 ≤ X / (k:ℝ) := (one_le_div hkposR).mpr hkle
    have hpt := one_add_log_le_quarter_rpow h1
    have hsplit : (X / (k:ℝ))^(1/4 : ℝ) = X^(1/4 : ℝ) / (k:ℝ)^(1/4 : ℝ) := by
      rw [Real.div_rpow hxpos.le hkposR.le]
    have h5 : (k:ℝ)^(3/4 : ℝ) * (k:ℝ)^(1/4 : ℝ) = (k:ℝ) := by
      have h8 : (k:ℝ)^((3/4 : ℝ) + (1/4 : ℝ))
          = (k:ℝ)^(3/4 : ℝ) * (k:ℝ)^(1/4 : ℝ) := Real.rpow_add hkposR _ _
      have h9 : (k:ℝ)^((3/4 : ℝ) + (1/4 : ℝ)) = (k:ℝ) := by
        have h10 : (3/4 : ℝ) + (1/4 : ℝ) = 1 := by norm_num
        rw [h10, Real.rpow_one]
      rw [← h8, h9]
    have hkk : (k:ℝ) / (k:ℝ)^(1/4 : ℝ) = (k:ℝ)^(3/4 : ℝ) := by
      have hd : (k:ℝ)^(1/4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hkposR _)
      rw [div_eq_iff hd]
      exact h5.symm
    unfold lowWt
    calc (k:ℝ) / (Nat.totient k : ℝ) * (1 + Real.log (X / (k:ℝ)))
        ≤ (k:ℝ) / (Nat.totient k : ℝ)
            * ((4 / Real.exp (3/4 : ℝ)) * (X / (k:ℝ))^(1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpt hw
      _ = (4 / Real.exp (3/4 : ℝ)) * X^(1/4 : ℝ) * ((k:ℝ)^(3/4 : ℝ) / (Nat.totient k : ℝ)) := by
          rw [hsplit]
          field_simp
          exact ((mul_comm ((k:ℝ)^(1/4 : ℝ)) ((k:ℝ)^(3/4 : ℝ))).trans h5).symm
  calc lowWindowSum n X
      = ∑ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
          lowWt k * (1 + Real.log (X / (k:ℝ))) := rfl
    _ ≤ ∑ k ∈ n.divisors.filter (fun k : ℕ => (k:ℝ) ≤ X),
          (4 / Real.exp (3/4 : ℝ)) * X^(1/4 : ℝ) * ((k:ℝ)^(3/4 : ℝ) / (Nat.totient k : ℝ)) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ n.divisors, (4 / Real.exp (3/4 : ℝ)) * X^(1/4 : ℝ) * ((k:ℝ)^(3/4 : ℝ) / (Nat.totient k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => by
            have hi0 : i ≠ 0 := by
              intro h
              exact hn (Nat.eq_zero_of_zero_dvd (h ▸ (Nat.mem_divisors.mp hi).1))
            have hiR : 0 ≤ (i:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hi0).le
            have hφ : (0:ℝ) < Nat.totient i := by
              exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hi0)
            exact mul_nonneg (by positivity)
              (div_nonneg (Real.rpow_nonneg hiR (3/4 : ℝ)) hφ.le))
    _ = (4 / Real.exp (3/4 : ℝ)) * X^(1/4 : ℝ)
        * ∑ k ∈ n.divisors, ((k:ℝ)^(3/4 : ℝ) / (Nat.totient k : ℝ)) := by
          rw [Finset.mul_sum]

end LowWindowSum

/-! ### 平方自由除子权 kw = 1/(φ(l)·l) 的 Euler 乘积上界 -/

/-- 平方自由除子权 `kw l = 1/(φ(l)·l)`（`l = 0` 时取 0）。 -/
noncomputable def kw : ArithmeticFunction ℝ where
  toFun l := if l = 0 then 0 else 1/((Nat.totient l : ℝ) * (l:ℝ))
  map_zero' := rfl

lemma kw_apply (l : ℕ) : kw l = if l = 0 then 0 else 1/((Nat.totient l : ℝ)*(l:ℝ)) := rfl

lemma kw_apply_ne_zero {l : ℕ} (hl : l ≠ 0) : kw l = 1/((Nat.totient l : ℝ)*(l:ℝ)) := by
  simp [kw_apply, hl]

lemma kw_nonneg (l : ℕ) : 0 ≤ kw l := by
  rw [kw_apply]
  split_ifs with h
  · exact le_refl _
  · have hpos : (0:ℝ) ≤ (Nat.totient l : ℝ) * (l:ℝ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)).le
        (Nat.pos_of_ne_zero h).le
    exact div_nonneg zero_le_one hpos

lemma kw_one : kw 1 = 1 := by simp [kw_apply, Nat.totient_one]

lemma kw_coprime_mul {m n : ℕ} (hmn : m.Coprime n) : kw (m*n) = kw m * kw n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := by simpa using hmn
    simp [kw_apply, hn]
  · by_cases hn : n = 0
    · subst hn
      have hm1 : m = 1 := by simpa using hmn
      simp [kw_apply, hm1]
    · rw [kw_apply_ne_zero (mul_ne_zero hm hn), kw_apply_ne_zero hm, kw_apply_ne_zero hn,
        Nat.totient_mul hmn]
      push_cast
      field_simp

lemma kw_isMult : kw.IsMultiplicative := ⟨kw_one, kw_coprime_mul⟩

lemma kw_prime {p : ℕ} (hp : p.Prime) : kw p = 1/((p:ℝ) * ((p:ℝ) - 1)) := by
  have h1 : (1:ℕ) ≤ p := hp.one_lt.le
  rw [kw_apply_ne_zero hp.ne_zero, Nat.totient_prime hp]
  push_cast [Nat.cast_sub h1]
  ring

lemma one_add_le_exp' (t : ℝ) : 1 + t ≤ Real.exp t := by
  by_cases h : 0 < 1 + t
  · rw [← Real.exp_log h, Real.exp_le_exp]
    linarith [Real.log_le_sub_one_of_pos h]
  · have hexp : 0 < Real.exp t := Real.exp_pos t
    linarith

lemma coprime_of_ne_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  exact hne ((hq.dvd_iff_eq hp.ne_one).mp hd).symm

lemma exists_eq_of_dvd_prod_of_primes {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime) (hd : p ∣ ∏ r ∈ s, r) : ∃ q ∈ s, p = q := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, (hap.dvd_iff_eq hp.ne_one).mp h |>.symm⟩
    · obtain ⟨q, hq, heq⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) h
      exact ⟨q, Finset.mem_insert_of_mem hq, heq⟩

/-- 互素素数集上的 powerset 求和 = (1+kw) 乘积。 -/
lemma sum_powerset_kw (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ S ∈ s.powerset, kw (∏ r ∈ S, r) = ∏ r ∈ s, (1 + kw r) := by
  induction s using Finset.induction with
  | empty => simp [kw_one]
  | insert q s hq ih =>
    have hqp : q.Prime := hs q (Finset.mem_insert_self q s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcps : ∀ S ∈ s.powerset, q.Coprime (∏ r ∈ S, r) := by
      intro S hS
      refine Nat.Coprime.prod_right (fun r hr => ?_)
      have hrs : r ∈ s := Finset.mem_powerset.mp hS hr
      exact coprime_of_ne_of_prime hqp (hs' r hrs) (by intro hc; subst hc; exact hq hrs)
    have hdisj : Disjoint s.powerset (s.powerset.image (fun S : Finset ℕ => insert q S)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨S, hS, heq⟩
      exact hq (Finset.mem_powerset.mp hx1 (heq ▸ Finset.mem_insert_self q S))
    have hinj : (s.powerset : Set (Finset ℕ)).InjOn (fun S : Finset ℕ => insert q S) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have heq' : insert q S₁ = insert q S₂ := heq
      ext x
      by_cases hx : x = q
      · subst hx
        have h1 : x ∉ S₁ := fun hc => hq (Finset.mem_powerset.mp hS₁ hc)
        have h2 : x ∉ S₂ := fun hc => hq (Finset.mem_powerset.mp hS₂ hc)
        simp [h1, h2]
      · have hmem : x ∈ insert q S₁ ↔ x ∈ insert q S₂ := by rw [heq']
        simpa [Finset.mem_insert, hx] using hmem
    have hprodS : ∀ S ∈ s.powerset, kw (∏ r ∈ S, r) = ∏ r ∈ S, kw r := fun S hS =>
      kw_isMult.map_prod_of_prime S (fun r hr => hs' r (Finset.mem_powerset.mp hS hr))
    have hsum_kw : ∑ S ∈ s.powerset, ∏ r ∈ S, kw r = ∏ r ∈ s, (1 + kw r) := by
      rw [← ih hs']
      exact Finset.sum_congr rfl (fun S hS => (hprodS S hS).symm)
    have hsplit : ∀ S ∈ s.powerset, kw (∏ r ∈ insert q S, r) = kw q * ∏ r ∈ S, kw r := by
      intro S hS
      have hqS : q ∉ S := fun hc => hq (Finset.mem_powerset.mp hS hc)
      rw [Finset.prod_insert hqS, kw_coprime_mul (hcps S hS), hprodS S hS]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, ih hs',
      Finset.sum_congr rfl (fun S hS => hsplit S hS), ← Finset.mul_sum, hsum_kw,
      Finset.prod_insert hq]
    ring

/-- 不同素数之积的素因子集恰为该集合。 -/
lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ r ∈ s, r).primeFactors = s := by
  induction s using Finset.induction with
  | empty => simp
  | insert q s hq ih =>
    have hq0 : q ≠ 0 := (hs q (Finset.mem_insert_self q s)).ne_zero
    have hP0 : ∏ r ∈ s, r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => (hs r (Finset.mem_insert_of_mem hr)).ne_zero)
    rw [Finset.prod_insert hq, Nat.primeFactors_mul hq0 hP0,
      Nat.Prime.primeFactors (hs q (Finset.mem_insert_self q s)),
      ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)), Finset.insert_eq]

/-! ## 望远镜尾部和 -/

lemma sum_Icc_recip_eq (N : ℕ) (hN : 32 ≤ N) :
    ∑ n ∈ Finset.Icc 32 N, 1/((n:ℝ) * ((n:ℝ) - 1)) = 1/31 - 1/(N:ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN32 : 32 ≤ N
    · have hsum := ih (by omega : 32 ≤ N)
      have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hN1 : (N:ℝ) + 1 ≠ 0 := by linarith
      have hIcc : Finset.Icc 32 (N + 1) = insert (N + 1) (Finset.Icc 32 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc] : N + 1 ∉ Finset.Icc 32 N), hsum]
      have hcast : ((N + 1 : ℕ) : ℝ) = (N:ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hN0, hN1] <;> ring
    · have hN31 : N = 31 := by omega
      subst hN31
      have hIcc : Finset.Icc 32 32 = insert 32 (Finset.Icc 32 31) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by decide : 32 ∉ Finset.Icc 32 31),
        Finset.Icc_eq_empty (by norm_num : ¬ (32:ℕ) ≤ 31), Finset.sum_empty]
      norm_num

lemma sum_Icc_recip_le_31 (N : ℕ) : ∑ n ∈ Finset.Icc 32 N, 1/((n:ℝ) * ((n:ℝ) - 1)) ≤ 1/31 := by
  by_cases h : 32 ≤ N
  · rw [sum_Icc_recip_eq N h]
    have hNpos : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hinv : 0 ≤ 1/(N:ℝ) := div_nonneg zero_le_one hNpos.le
    linarith
  · rw [Finset.Icc_eq_empty (by omega : ¬ (32:ℕ) ≤ N), Finset.sum_empty]
    norm_num

/-! ## 素数乘积 ≤ 2 -/

/-- 诸因子 ≥ 1 时乘积 ≥ 1（ℝ 版本）。 -/
lemma one_le_prod_of_one_le' (t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    1 ≤ ∏ i ∈ t, f i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    calc (1:ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ 1 * ∏ i ∈ t, f i :=
        mul_le_mul_of_nonneg_left
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (by norm_num)
      _ ≤ f a * ∏ i ∈ t, f i :=
        mul_le_mul_of_nonneg_right (hf a (Finset.mem_insert_self a t))
          (Finset.prod_nonneg (fun i hi => zero_le_one.trans
            (hf i (Finset.mem_insert_of_mem hi))))

theorem prod_kw_le_two (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (N : ℕ) (hN : ∀ p ∈ s, p ≤ N) :
    ∏ p ∈ s, (1 + kw p) ≤ 2 := by
  classical
  have hkw : ∀ p ∈ s, kw p = 1/((p:ℝ) * ((p:ℝ) - 1)) := fun p hp => kw_prime (hs p hp)
  set s1 : Finset ℕ := s.filter (fun p => p ≤ 31) with hs1def
  set s2 : Finset ℕ := s.filter (fun p => ¬ p ≤ 31) with hs2def
  have hunion : s1 ∪ s2 = s := by
    rw [hs1def, hs2def, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint s1 s2 := by
    rw [hs1def, hs2def, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x ≤ 31 := (Finset.mem_filter.mp hx1).2
    have h2 : ¬ x ≤ 31 := (Finset.mem_filter.mp hx2).2
    omega
  have hsplit : ∏ p ∈ s, (1 + kw p) = (∏ p ∈ s1, (1 + kw p)) * (∏ p ∈ s2, (1 + kw p)) := by
    rw [← Finset.prod_union hdisj, hunion]
  -- 小素数部分：显式 11-素数乘积 ≤ 60/31
  have hS31eq : (Finset.Icc 1 31).filter Nat.Prime
      = ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by decide
  have hs1sub : s1 ⊆ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by
    intro p hp
    have hp1 : p ∈ s := (Finset.mem_filter.mp hp).1
    have hp2 : p ≤ 31 := (Finset.mem_filter.mp hp).2
    have hpp : p.Prime := hs p hp1
    have hlt : 1 < p := hpp.one_lt
    rw [← hS31eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp2⟩, hpp⟩
  have h31 : ∏ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ), (1 + kw p) ≤ 60/31 := by
    have h2 : kw 2 = 1/((2:ℝ)*((2:ℝ)-1)) := kw_prime (by decide)
    have h3 : kw 3 = 1/((3:ℝ)*((3:ℝ)-1)) := kw_prime (by decide)
    have h5 : kw 5 = 1/((5:ℝ)*((5:ℝ)-1)) := kw_prime (by decide)
    have h7 : kw 7 = 1/((7:ℝ)*((7:ℝ)-1)) := kw_prime (by decide)
    have h11 : kw 11 = 1/((11:ℝ)*((11:ℝ)-1)) := kw_prime (by decide)
    have h13 : kw 13 = 1/((13:ℝ)*((13:ℝ)-1)) := kw_prime (by decide)
    have h17 : kw 17 = 1/((17:ℝ)*((17:ℝ)-1)) := kw_prime (by decide)
    have h19 : kw 19 = 1/((19:ℝ)*((19:ℝ)-1)) := kw_prime (by decide)
    have h23 : kw 23 = 1/((23:ℝ)*((23:ℝ)-1)) := kw_prime (by decide)
    have h29 : kw 29 = 1/((29:ℝ)*((29:ℝ)-1)) := kw_prime (by decide)
    have h31' : kw 31 = 1/((31:ℝ)*((31:ℝ)-1)) := kw_prime (by decide)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31']
    norm_num
  have hsmall : ∏ p ∈ s1, (1 + kw p) ≤ 60/31 := by
    have hfac : ∀ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ), 1 ≤ 1 + kw p :=
      fun p _ => le_add_of_nonneg_right (kw_nonneg p)
    have h1 : ∏ p ∈ s1, (1 + kw p) ≤
        (∏ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) \ s1, (1 + kw p)) *
          (∏ p ∈ s1, (1 + kw p)) := by
      have hb : 1 ≤ ∏ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) \ s1, (1 + kw p) :=
        one_le_prod_of_one_le' _ _ (fun p hp => hfac p (Finset.mem_sdiff.mp hp).1)
      have hc : 0 ≤ ∏ p ∈ s1, (1 + kw p) :=
        Finset.prod_nonneg (fun p _ => add_nonneg zero_le_one (kw_nonneg p))
      calc ∏ p ∈ s1, (1 + kw p) = 1 * ∏ p ∈ s1, (1 + kw p) := (one_mul _).symm
        _ ≤ (∏ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) \ s1, (1 + kw p)) *
              (∏ p ∈ s1, (1 + kw p)) := mul_le_mul_of_nonneg_right hb hc
    have h2 : (∏ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) \ s1, (1 + kw p)) *
        (∏ p ∈ s1, (1 + kw p)) = ∏ p ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ), (1 + kw p) :=
      Finset.prod_sdiff hs1sub
    exact le_trans h1 (h2 ▸ h31)
  -- 大素数部分：≤ exp(1/31)
  have hsub2 : s2 ⊆ Finset.Icc 32 N := by
    intro p hp
    have hp1 : p ∈ s := (Finset.mem_filter.mp hp).1
    have hp2 : ¬ p ≤ 31 := (Finset.mem_filter.mp hp).2
    have hpN : p ≤ N := hN p hp1
    exact Finset.mem_Icc.mpr ⟨by omega, hpN⟩
  have hpos : ∀ n ∈ Finset.Icc 32 N, 0 < (n:ℝ) * ((n:ℝ) - 1) := by
    intro n hn
    have h32 : (32:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact mul_pos (by linarith) (by linarith)
  have hbig : ∏ p ∈ s2, (1 + kw p) ≤ Real.exp (1/31) := by
    have hfactor : ∀ p ∈ s2, 1 + kw p ≤ Real.exp (1/((p:ℝ) * ((p:ℝ) - 1))) := by
      intro p hp
      rw [hkw p (Finset.mem_filter.mp hp).1]
      exact one_add_le_exp' _
    have hstep1 : ∏ p ∈ s2, (1 + kw p)
        ≤ ∏ p ∈ s2, Real.exp (1/((p:ℝ) * ((p:ℝ) - 1))) :=
      Finset.prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (kw_nonneg p)) hfactor
    have hstep2 : ∏ p ∈ s2, Real.exp (1/((p:ℝ) * ((p:ℝ) - 1)))
        = Real.exp (∑ p ∈ s2, 1/((p:ℝ) * ((p:ℝ) - 1))) := (Real.exp_sum s2 _).symm
    have hsum2 : ∑ p ∈ s2, 1/((p:ℝ) * ((p:ℝ) - 1))
        ≤ ∑ n ∈ Finset.Icc 32 N, 1/((n:ℝ) * ((n:ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2
        (fun n hn _ => div_nonneg zero_le_one (le_of_lt (hpos n hn)))
    calc ∏ p ∈ s2, (1 + kw p)
        ≤ ∏ p ∈ s2, Real.exp (1/((p:ℝ) * ((p:ℝ) - 1))) := hstep1
      _ = Real.exp (∑ p ∈ s2, 1/((p:ℝ) * ((p:ℝ) - 1))) := hstep2
      _ ≤ Real.exp (1/31) := Real.exp_le_exp.mpr (le_trans hsum2 (sum_Icc_recip_le_31 N))
  have hexp31 : Real.exp (1/31) ≤ 31/30 := by
    have h1 : Real.log (30/31) ≤ 30/31 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : (31:ℝ)/30 = (30/31)⁻¹ := by field_simp
    have h3 : 1/31 ≤ Real.log ((31:ℝ)/30) := by rw [h2, Real.log_inv]; linarith
    rw [← Real.exp_log (by norm_num : 0 < (31:ℝ)/30)]
    exact Real.exp_le_exp.mpr h3
  have hpos1 : 0 ≤ ∏ p ∈ s1, (1 + kw p) :=
    Finset.prod_nonneg (fun p _ => add_nonneg zero_le_one (kw_nonneg p))
  have hpos2 : 0 ≤ ∏ p ∈ s2, (1 + kw p) :=
    Finset.prod_nonneg (fun p _ => add_nonneg zero_le_one (kw_nonneg p))
  calc ∏ p ∈ s, (1 + kw p)
      = (∏ p ∈ s1, (1 + kw p)) * (∏ p ∈ s2, (1 + kw p)) := hsplit
    _ ≤ (60/31) * Real.exp (1/31) := mul_le_mul hsmall hbig hpos2 (by norm_num)
    _ ≤ (60/31) * (31/30) := mul_le_mul_of_nonneg_left hexp31 (by norm_num)
    _ = 2 := by norm_num

/-! ## 主定理：平方自由除子的 kw-和 ≤ 2 -/

/-- **K-引理**：`∑_{l≤N, squarefree} 1/(φ(l)·l) ≤ 2`（精确 Euler 乘积
`∏_p (1 + 1/(p(p-1)))` 在 31 处截断：前 11 素数乘积 ≤ 60/31，尾部
`exp(∑_{p>31} 1/(p(p-1))) ≤ exp(1/31) ≤ 31/30`，而 `(60/31)·(31/30) = 2`）。 -/
theorem kw_sum_le_two (N : ℕ) : ∑ l ∈ (Finset.Icc 1 N).filter Squarefree, kw l ≤ 2 := by
  classical
  set s : Finset ℕ := (Finset.range (N+1)).filter Nat.Prime with hsdef
  set P : ℕ := ∏ r ∈ s, r with hPdef
  have hs : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hs p hp).ne_zero)
  have hNle : ∀ p ∈ s, p ≤ N := fun p hp =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hsub : (Finset.Icc 1 N).filter Squarefree ⊆ P.divisors.filter Squarefree := by
    intro l hl
    have hI : l ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hl).1
    have hsq : Squarefree l := (Finset.mem_filter.mp hl).2
    have h1l : 1 ≤ l := (Finset.mem_Icc.mp hI).1
    have hl0 : l ≠ 0 := by omega
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP0⟩, hsq⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset l.primeFactors s id
      (fun p hp => Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · have hp1 : p ∣ l := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≤ l := Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hp1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (le_trans hp2 (Finset.mem_Icc.mp hI).2))
    · exact Nat.prime_of_mem_primeFactors hp
  have hid : ∑ d ∈ P.divisors.filter Squarefree, kw d = ∏ r ∈ s, (1 + kw r) := by
    have hnorm : (UniqueFactorizationMonoid.normalizedFactors P).toFinset = s := by
      rw [Nat.factors_eq P]
      exact primeFactors_prod_primes s hs
    rw [Nat.sum_divisors_filter_squarefree hP0, hnorm, ← sum_powerset_kw s hs]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.prod_val]
    exact congrArg kw (Finset.prod_congr rfl (fun _ _ => rfl))
  calc ∑ l ∈ (Finset.Icc 1 N).filter Squarefree, kw l
      ≤ ∑ d ∈ P.divisors.filter Squarefree, kw d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => kw_nonneg d)
    _ = ∏ r ∈ s, (1 + kw r) := hid
    _ ≤ 2 := prod_kw_le_two s hs N hNle

/-! ## T(N) 的改进常数：`8·(1+ln N)` -/

/-- `Σ_{c≤N} 1/(c²·φ(c)) ≤ 2`：用 `φ(c) ≥ 1` 与 `Σ 1/c² ≤ 2 - 1/N`（伸缩和）。
这比旧链的 `Σ 2^ω(c)/c³ ≤ 9/4` 更紧，且不需要 Euler 乘积。 -/
theorem tb_sum_inv_phi_sq_le_two (N : ℕ) :
    (∑ c ∈ Finset.Icc 1 N, (1:ℝ)/(((c:ℝ)^2)*(Nat.totient c : ℝ))) ≤ 2 := by
  classical
  by_cases hN : 1 ≤ N
  case neg =>
    have hN0 : N = 0 := by omega
    subst hN0
    have hE : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    norm_num
  ·
    have hterm : ∀ k : ℕ, 1 ≤ k →
        (1:ℝ)/(((k:ℝ)^2)*(Nat.totient k : ℝ)) ≤ 1/((k:ℝ)^2) := by
      intro k hk
      have hk0 : (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr (by omega)
      have hφ : (0:ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hφ1 : (1:ℝ) ≤ (Nat.totient k : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
      have hle : (k:ℝ)^2 ≤ (k:ℝ)^2 * (Nat.totient k : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hφ1 (sq_nonneg (k:ℝ))
      rw [div_le_div_iff₀ (mul_pos (pow_pos hk0 2) hφ) (pow_pos hk0 2)]
      linarith
    have hstep : ∀ k : ℕ, 1 ≤ k →
        (∑ c ∈ Finset.Icc 1 k, (1:ℝ)/(((c:ℝ)^2)*(Nat.totient c : ℝ))) ≤ 2 - 1/(k:ℝ) →
        (∑ c ∈ Finset.Icc 1 (k+1), (1:ℝ)/(((c:ℝ)^2)*(Nat.totient c : ℝ))) ≤ 2 - 1/((k+1:ℕ):ℝ) := by
      intro k hk h
      have hins : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (k+1:ℕ) ∉ Finset.Icc 1 k := by simp [Finset.mem_Icc]
      have h1 : (1:ℝ)/(((k:ℝ)+1)^2*(Nat.totient (k+1) : ℝ)) ≤ 1/((k:ℝ)+1)^2 := by
        have hh := hterm (k+1) (by omega)
        rwa [Nat.cast_add_one] at hh
      have hkpos : (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1pos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have h2 : (1:ℝ)/((k:ℝ)+1)^2 ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
        have hsub : 1/(k:ℝ) - 1/((k:ℝ)+1) = 1/((k:ℝ)*((k:ℝ)+1)) := by
          field_simp
          ring
        rw [hsub, div_le_div_iff₀ (pow_pos hk1pos 2) (mul_pos hkpos hk1pos)]
        nlinarith
      rw [hins, Finset.sum_insert hnotmem, Nat.cast_add_one]
      linarith
    have hmain : ∀ k : ℕ, 1 ≤ k →
        (∑ c ∈ Finset.Icc 1 k, (1:ℝ)/(((c:ℝ)^2)*(Nat.totient c : ℝ))) ≤ 2 - 1/(k:ℝ) := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ n ih =>
        intro hn
        rcases Nat.eq_zero_or_pos n with h0 | hp
        · subst h0
          have hI : Finset.Icc 1 (0+1) = {1} := by simp
          rw [hI, Finset.sum_singleton]
          norm_num [Nat.totient_one]
        · exact hstep n hp (ih hp)
    have hfin := hmain N hN
    have hpos : (0:ℝ) ≤ 1/(N:ℝ) := by positivity
    linarith

/-- 固定 `c` 的平方自由倍数上的内层和
`Σ_{d≤N, c∣d, sqfree d} 1/(φ(d)·d) ≤ 2/(c·φ(c))`（K-引理的推论）。 -/
theorem tb_inner_cbound_sqfree (N : ℕ) (c : ℕ) (hc : 1 ≤ c) :
    (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
        (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ))) ≤ 2/((c:ℝ)*(Nat.totient c : ℝ)) := by
  classical
  have hc0 : (0:ℝ) < (c:ℝ) := Nat.cast_pos.mpr (by omega)
  have hcφ : (0:ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdenpos : (0:ℝ) < (c:ℝ)*(Nat.totient c : ℝ) := mul_pos hc0 hcφ
  -- 1. 重排为 d = c·j 上的指示函数和
  have h1 : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
        (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))
      = ∑ j ∈ Finset.Icc 1 (N / c),
          (if Squarefree (c*j) then (1:ℝ)/((Nat.totient (c*j) : ℝ)*((c*j:ℕ):ℝ)) else 0) := by
    have hA : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
        (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))
        = ∑ d ∈ Finset.Icc 1 N,
            (if c ∣ d ∧ Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0) :=
      Finset.sum_filter (fun d => c ∣ d ∧ Squarefree d) (fun d => (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))
    have hB : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d),
        (if Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0))
        = ∑ d ∈ Finset.Icc 1 N,
            (if c ∣ d then (if Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0) else 0) :=
      Finset.sum_filter (fun d => c ∣ d)
        (fun d => if Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0)
    have hC : (∑ d ∈ Finset.Icc 1 N,
            (if c ∣ d then (if Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0) else 0))
        = (∑ d ∈ Finset.Icc 1 N,
            (if c ∣ d ∧ Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0)) := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      by_cases hcd : c ∣ d <;> by_cases hsf : Squarefree d <;> simp [hcd, hsf]
    rw [hA, ← hC, ← hB, tb_sum_multiples c hc N
      (fun d => if Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0)]
  -- 2. 逐项放缩到平方自由 kw-权
  have h2 : ∀ j ∈ Finset.Icc 1 (N / c),
      (if Squarefree (c*j) then (1:ℝ)/((Nat.totient (c*j) : ℝ)*((c*j:ℕ):ℝ)) else 0)
        ≤ (1/((c:ℝ)*(Nat.totient c : ℝ))) * (if Squarefree j then kw j else 0) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : j ≠ 0 := by omega
    by_cases hsf : Squarefree (c*j)
    · rw [if_pos hsf, if_pos (hsf.squarefree_of_dvd (Nat.dvd_mul_left j c))]
      have hcop : c.Coprime j := Nat.coprime_of_squarefree_mul hsf
      have hφ : (Nat.totient (c*j) : ℝ) = (Nat.totient c : ℝ)*(Nat.totient j : ℝ) := by
        exact_mod_cast Nat.totient_mul hcop
      have hkw : kw j = 1/((Nat.totient j : ℝ)*(j:ℝ)) := kw_apply_ne_zero hj0
      have hcjr : ((c*j:ℕ):ℝ) = (c:ℝ)*(j:ℝ) := by rw [Nat.cast_mul]
      have hden1 : (0:ℝ) < ((Nat.totient c : ℝ)*(Nat.totient j : ℝ))*((c:ℝ)*(j:ℝ)) := by
        refine mul_pos (mul_pos (by exact_mod_cast Nat.totient_pos.mpr (by omega))
          (by exact_mod_cast Nat.totient_pos.mpr (by omega)))
          (mul_pos hc0 (Nat.cast_pos.mpr hj1))
      have hden2 : (0:ℝ) < ((c:ℝ)*(Nat.totient c : ℝ))*((Nat.totient j : ℝ)*(j:ℝ)) := by
        refine mul_pos (mul_pos hc0 (by exact_mod_cast Nat.totient_pos.mpr (by omega)))
          (mul_pos (by exact_mod_cast Nat.totient_pos.mpr (by omega))
            (Nat.cast_pos.mpr hj1))
      have hconv : (1/((c:ℝ)*(Nat.totient c : ℝ))) * (1/((Nat.totient j : ℝ)*(j:ℝ)))
          = 1/(((c:ℝ)*(Nat.totient c : ℝ))*((Nat.totient j : ℝ)*(j:ℝ))) := by
        field_simp
      rw [hkw, hcjr, hφ, hconv, div_le_div_iff₀ hden1 hden2, one_mul, one_mul]
      exact le_of_eq (by ring)
    · rw [if_neg hsf]
      by_cases hsj : Squarefree j
      · rw [if_pos hsj]
        exact mul_nonneg (div_nonneg zero_le_one hdenpos.le) (kw_nonneg j)
      · rw [if_neg hsj, mul_zero]
  -- 3. 求和并用 K-引理收尾
  have h3 : (∑ j ∈ (Finset.Icc 1 (N / c)).filter Squarefree, kw j)
      ≤ ∑ l ∈ (Finset.Icc 1 N).filter Squarefree, kw l := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => kw_nonneg l)
    intro j hj
    obtain ⟨hjI, hjsf⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨?_, hjsf⟩
    have hjle : j ≤ N / c := (Finset.mem_Icc.mp hjI).2
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1, le_trans hjle (Nat.div_le_self N c)⟩
  calc (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
        (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))
      = ∑ j ∈ Finset.Icc 1 (N / c),
          (if Squarefree (c*j) then (1:ℝ)/((Nat.totient (c*j) : ℝ)*((c*j:ℕ):ℝ)) else 0) := h1
    _ ≤ ∑ j ∈ Finset.Icc 1 (N / c), (1/((c:ℝ)*(Nat.totient c : ℝ))) * (if Squarefree j then kw j else 0) :=
        Finset.sum_le_sum (fun j hj => h2 j hj)
    _ = (1/((c:ℝ)*(Nat.totient c : ℝ))) * ∑ j ∈ (Finset.Icc 1 (N / c)).filter Squarefree, kw j := by
        rw [← Finset.mul_sum, ← Finset.sum_filter Squarefree (fun j => kw j)]
    _ ≤ (1/((c:ℝ)*(Nat.totient c : ℝ))) * ∑ l ∈ (Finset.Icc 1 N).filter Squarefree, kw l :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (1/((c:ℝ)*(Nat.totient c : ℝ))) * 2 := mul_le_mul_of_nonneg_left (kw_sum_le_two N) (by positivity)
    _ = 2/((c:ℝ)*(Nat.totient c : ℝ)) := by ring

/-- 平方自由 `d,e` 上的双除子和 `Σ 1/(lcm(d,e)·φ(d)·φ(e)) ≤ 8`：
`gcd` 用 `Σ_{c∣gcd} φ(c)` 展开后按 `c` 折叠，内层用 `tb_inner_cbound_sqfree`（≤ 2/(cφc)），
外层用 `tb_sum_inv_phi_sq_le_two`（≤ 2），总常数 `4·2 = 8`。 -/
theorem tb_lcm_totient_sqfree_sum_le (N : ℕ) :
    (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) ≤ 8 := by
  classical
  by_cases hN1 : 1 ≤ N
  case neg =>
    have hN0 : N = 0 := by omega
    subst hN0
    have hE : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.filter_empty, Finset.sum_empty]
    norm_num
  ·
    -- 0. 逐点：1/(lcm·φd·φe) = (1/(φd·d))·(1/(φe·e))·gcd(d,e)
    have hpt : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree, ∀ e ∈ (Finset.Icc 1 N).filter Squarefree,
        1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
          = (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) * (Nat.gcd d e : ℝ) := by
      intro d hd e he
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he0 : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hgl : ((Nat.gcd d e : ℝ)*(Nat.lcm d e : ℝ)) = (d:ℝ)*(e:ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      have hφd : (Nat.totient d : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr (by omega))
      have hφe : (Nat.totient e : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr (by omega))
      have hlc : (Nat.lcm d e : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.lcm_pos (by omega) (by omega))
      have hgc : (Nat.gcd d e : ℝ) ≠ 0 := by
        have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
        have hne : Nat.gcd d e ≠ 0 := fun h0 =>
          absurd (Nat.eq_zero_of_zero_dvd (h0 ▸ hgd)) (by omega)
        exact Nat.cast_ne_zero.mpr hne
      have hs1 : (1:ℝ)/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
          = (1/(Nat.lcm d e : ℝ)) * (1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ))) := by
        field_simp
      have hs2 : (1:ℝ)/(Nat.lcm d e : ℝ) = (Nat.gcd d e : ℝ)/((d:ℝ)*(e:ℝ)) := by
        rw [← hgl]
        field_simp
      have hs3 : ((Nat.gcd d e : ℝ)/((d:ℝ)*(e:ℝ))) * (1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
          = (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) * (Nat.gcd d e : ℝ) := by
        field_simp
      rw [hs1, hs2, hs3]
    -- 1. gcd(d,e) = Σ_{c≤N} [c∣d][c∣e]·φ(c)
    have hgcdsum : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree, ∀ e ∈ (Finset.Icc 1 N).filter Squarefree,
        (Nat.gcd d e : ℝ)
          = ∑ c ∈ Finset.Icc 1 N, (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0) := by
      intro d hd e he
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
      have hgd1 : 1 ≤ Nat.gcd d e := by
        by_contra h
        have h0 : Nat.gcd d e = 0 := by omega
        exact absurd (Nat.eq_zero_of_zero_dvd (h0 ▸ hgd)) (by omega)
      have hgdN : Nat.gcd d e ≤ N := Nat.le_trans
        (Nat.le_of_dvd (by omega) hgd) (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have h0 : (Nat.gcd d e : ℝ) = ∑ c ∈ (Nat.gcd d e).divisors, (Nat.totient c : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd d e)).symm
      rw [h0, tb_sum_div_indicator (Nat.gcd d e) hgd1 hgdN (fun c => (Nat.totient c : ℝ))]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : c ∣ d ∧ c ∣ e
      · rw [if_pos hc, if_pos (Nat.dvd_gcd_iff.mpr hc)]
      · rw [if_neg (fun hcc => hc (Nat.dvd_gcd_iff.mp hcc)), if_neg (fun hcc => hc hcc)]
    -- 2. 固定 c 的折叠
    have hfix : ∀ c : ℕ,
        (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
            (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ)))
              * (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0))
          = (Nat.totient c : ℝ) * (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
              (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))^2 := by
      intro c
      have hsplit : (∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
            ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
              (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ)))
                * (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0))
          = (Nat.totient c : ℝ) * ((∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
                (if c ∣ d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0)) *
              (∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                (if c ∣ e then (1:ℝ)/((Nat.totient e : ℝ)*(e:ℝ)) else 0))) := by
        rw [Finset.sum_mul_sum (Finset.filter (Squarefree : ℕ → Prop) (Finset.Icc 1 N))
          (Finset.filter (Squarefree : ℕ → Prop) (Finset.Icc 1 N))
          (fun x => (if c ∣ x then (1:ℝ)/((Nat.totient x : ℝ)*(x:ℝ)) else 0))
          (fun x => (if c ∣ x then (1:ℝ)/((Nat.totient x : ℝ)*(x:ℝ)) else 0))]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
        by_cases hcd : c ∣ d <;> by_cases hce : c ∣ e <;> simp [hcd, hce, mul_comm] <;> ring
      have hinner : (∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
            (if c ∣ d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0))
          = ∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
              (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) := by
        have h1 : (∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
              (if c ∣ d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0))
            = ∑ d ∈ Finset.Icc 1 N,
                (if Squarefree d then (if c ∣ d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0) else 0) :=
          Finset.sum_filter Squarefree (fun d => if c ∣ d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0)
        have h2 : (∑ d ∈ Finset.Icc 1 N,
                (if c ∣ d ∧ Squarefree d then (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) else 0))
            = ∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
                (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)) :=
          (Finset.sum_filter (fun d => c ∣ d ∧ Squarefree d)
              (fun d => (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))).symm
        rw [h1, ← h2]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        by_cases hcd : c ∣ d <;> by_cases hsf : Squarefree d <;> simp [hcd, hsf]
      rw [hsplit, hinner, ← pow_two]
    -- 3. 主折叠链
    have hcollapse : (∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
          ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
            (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) * (Nat.gcd d e : ℝ))
        = ∑ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) *
            (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
                (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))^2 := by
      calc (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
              (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) * (Nat.gcd d e : ℝ))
          = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
              (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) *
                ∑ c ∈ Finset.Icc 1 N, (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => ?_))
            rw [hgcdsum d hd e he]
        _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
              ∑ c ∈ Finset.Icc 1 N,
                (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) *
                  (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
            rw [Finset.mul_sum]
        _ = ∑ c ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
              ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) *
                  (if c ∣ d ∧ c ∣ e then (Nat.totient c : ℝ) else 0) := by
            exact (Finset.sum_congr rfl (fun d _ => Finset.sum_comm)).trans Finset.sum_comm
        _ = ∑ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) *
              (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
                  (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))^2 := by
            refine Finset.sum_congr rfl (fun c hc => hfix c)
    -- 4. 主链
    calc (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
            1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
        = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
            (1/((Nat.totient d : ℝ)*(d:ℝ))) * (1/((Nat.totient e : ℝ)*(e:ℝ))) * (Nat.gcd d e : ℝ) := by
          refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => hpt d hd e he))
      _ = ∑ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) *
            (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
                (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ)))^2 := hcollapse
      _ ≤ ∑ c ∈ Finset.Icc 1 N, (Nat.totient c : ℝ) * (2/((c:ℝ)*(Nat.totient c : ℝ)))^2 := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
          have hnn : (0:ℝ) ≤ (∑ d ∈ (Finset.Icc 1 N).filter (fun d => c ∣ d ∧ Squarefree d),
                (1:ℝ)/((Nat.totient d : ℝ)*(d:ℝ))) := by
            refine Finset.sum_nonneg (fun d _ => ?_)
            exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (tb_inner_cbound_sqfree N c hc1) 2)
            (le_of_lt (by exact_mod_cast Nat.totient_pos.mpr (by omega)))
      _ = 4 * ∑ c ∈ Finset.Icc 1 N, 1/(((c:ℝ)^2)*(Nat.totient c : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c hc => ?_)
          have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
          have hφc0 : (0:ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hc0 : (0:ℝ) < (c:ℝ) := Nat.cast_pos.mpr (by omega)
          have hφc : (Nat.totient c : ℝ) ≠ 0 := ne_of_gt hφc0
          have hcc : (c:ℝ) ≠ 0 := ne_of_gt hc0
          field_simp
          ring
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (tb_sum_inv_phi_sq_le_two N) (by norm_num)
      _ = 8 := by norm_num

set_option maxHeartbeats 10000000 in
/-- **改进主定理**：`T(N) = Σ_{m≤N} m/φ(m)² ≤ 8·(1+ln N)`。
与旧版 `tb_sum_totient_sq_le`（常数 36）同型，但双除子和保留平方自由权，
用 `tb_lcm_totient_sqfree_sum_le`（≤ 8）代替无权版（≤ 36）。 -/
theorem tb_sum_totient_sq_le_eight (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (m:ℝ)/((Nat.totient m : ℝ)^2)) ≤ 8 * (1 + Real.log N) := by
  classical
  by_cases hN1 : 1 ≤ N
  case neg =>
    have hN0 : N = 0 := by omega
    subst hN0
    have hE : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    norm_num [Real.log_zero]
  ·
    -- 0. 逐点恒等式：m/φ(m)² = (1/m)·(Σ_{d∣m, sqfree} 1/φ(d))²
    have hpt : ∀ m ∈ Finset.Icc 1 N, (m:ℝ)/((Nat.totient m : ℝ)^2)
        = (1/(m:ℝ)) * ((∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))^2) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : m ≠ 0 := by omega
      have hm0r : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hφ0 : (Nat.totient m : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.totient_pos.mpr (by omega))
      rw [tb_sum_inv_totient_eq_real m hm0]
      field_simp
    -- 1. 平方展开 + 双重指示函数化
    have hind : ∀ m ∈ Finset.Icc 1 N,
        (1/(m:ℝ)) * ((∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))^2)
        = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hu : (∑ d ∈ m.divisors.filter (Squarefree ·), (1:ℝ)/(Nat.totient d : ℝ))
          = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) :=
        tb_sum_divsf_indicator m hm1 hmN (fun d => (1:ℝ)/(Nat.totient d : ℝ))
      rw [hu, pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
    -- 2. 内层 m-和：保留平方自由指示
    have hinner : ∀ d ∈ Finset.Icc 1 N, ∀ e ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.Icc 1 N, (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)))
          ≤ (if Squarefree d ∧ Squarefree e then
              (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) else 0) := by
      intro d hd e he
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hlc1 : 1 ≤ Nat.lcm d e := by
        have h := Nat.lcm_pos (show (0:ℕ) < d by omega) (show (0:ℕ) < e by omega)
        omega
      have hlcpos : (0:ℝ) < Nat.lcm d e := by
        exact_mod_cast Nat.lcm_pos (by omega : (0:ℕ) < d) (by omega : (0:ℕ) < e)
      have hφdpos : (0:ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hφepos : (0:ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hdenpos : (0:ℝ) < (Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ) :=
        mul_pos (mul_pos hlcpos hφdpos) hφepos
      by_cases hsf : Squarefree d ∧ Squarefree e
      · -- 正情形：化为 lcm 倍数上的调和和
        rw [if_pos hsf]
        have hpt2 : ∀ m : ℕ, (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0))
            = (if d ∣ m ∧ e ∣ m then (1/(m:ℝ)) *
                (((1:ℝ)/(Nat.totient d : ℝ)) * ((1:ℝ)/(Nat.totient e : ℝ))) else 0) := by
          intro m
          by_cases hdm : d ∣ m <;> by_cases hem : e ∣ m <;> simp [hdm, hem, hsf.1, hsf.2]
        rw [Finset.sum_congr rfl (fun m _ => hpt2 m), ← Finset.sum_filter, ← Finset.sum_mul]
        have hfil : (Finset.Icc 1 N).filter (fun m => d ∣ m ∧ e ∣ m)
            = (Finset.Icc 1 N).filter (fun m => Nat.lcm d e ∣ m) := by
          refine Finset.filter_congr (fun m _ => ?_)
          constructor
          · intro h; exact Nat.lcm_dvd h.1 h.2
          · intro h
            exact ⟨Nat.dvd_trans (Nat.dvd_lcm_left d e) h, Nat.dvd_trans (Nat.dvd_lcm_right d e) h⟩
        rw [hfil, tb_sum_multiples (Nat.lcm d e) hlc1 N (fun m => 1/(m:ℝ))]
        have hsplit2 : (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), 1/((Nat.lcm d e * j : ℕ):ℝ))
            = (1/(Nat.lcm d e : ℝ)) * (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j) := by
          have hpt3 : ∀ j ∈ Finset.Icc 1 (N / Nat.lcm d e),
              1/((Nat.lcm d e * j : ℕ):ℝ) = (1/(Nat.lcm d e : ℝ)) * ((1:ℝ)/j) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj0 : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_mul]
            field_simp
          rw [Finset.sum_congr rfl (fun j hj => hpt3 j hj), ← Finset.mul_sum]
        rw [hsplit2]
        have hc : ((1:ℝ)/(Nat.totient d : ℝ)) * ((1:ℝ)/(Nat.totient e : ℝ))
            = 1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by field_simp
        rw [hc]
        have hH : (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j) ≤ 1 + Real.log N := by
          rcases Nat.eq_zero_or_pos (N / Nat.lcm d e) with h0 | hp
          · rw [h0]
            have hz : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hz, Finset.sum_empty]
            have hln : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
            linarith
          · have h1 := tb_harmonic (N / Nat.lcm d e)
            have hdivle : ((N / Nat.lcm d e : ℕ):ℝ) ≤ (N:ℝ) := by
              exact_mod_cast Nat.div_le_self N (Nat.lcm d e)
            have hlogle : Real.log ((N / Nat.lcm d e : ℕ):ℝ) ≤ Real.log N := by
              exact Real.log_le_log (by exact_mod_cast hp) hdivle
            linarith
        have hre : ((1:ℝ)/(Nat.lcm d e : ℝ) * (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j))
              * (1/((Nat.totient d : ℝ)*(Nat.totient e : ℝ)))
            = (∑ j ∈ Finset.Icc 1 (N / Nat.lcm d e), (1:ℝ)/j)
              / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          field_simp
        rw [hre]
        exact (div_le_div_iff₀ hdenpos hdenpos).mpr
          (mul_le_mul_of_nonneg_right hH (le_of_lt hdenpos))
      · -- 非平方自由：和为 0
        have hzero : ∀ m : ℕ, (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) = 0 := by
          intro m
          by_cases h1 : d ∣ m ∧ Squarefree d
          · rcases not_and_or.mp hsf with h | h
            · exact absurd h1.2 h
            · rw [if_pos h1, if_neg (fun hc => h hc.2)]
              ring
          · rw [if_neg h1]
            ring
        rw [Finset.sum_congr rfl (fun m _ => hzero m), Finset.sum_const_zero, if_neg hsf]
    -- 3. 主链：换序 + 内层界 + 平方自由双除子和 ≤ 8
    calc (∑ m ∈ Finset.Icc 1 N, (m:ℝ)/((Nat.totient m : ℝ)^2))
        = ∑ m ∈ Finset.Icc 1 N, (1/(m:ℝ)) * ((∑ d ∈ m.divisors.filter (Squarefree ·),
              (1:ℝ)/(Nat.totient d : ℝ))^2) := by
          exact Finset.sum_congr rfl (fun m hm => hpt m hm)
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
          exact Finset.sum_congr rfl (fun m hm => hind m hm)
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
          exact Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            (1/(m:ℝ)) * ((if d ∣ m ∧ Squarefree d then (1:ℝ)/(Nat.totient d : ℝ) else 0) *
              (if e ∣ m ∧ Squarefree e then (1:ℝ)/(Nat.totient e : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
            (if Squarefree d ∧ Squarefree e then
                (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
              else 0) := by
          refine Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => ?_))
          exact hinner d hd e he
      _ = (1+Real.log N) * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
            ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
              1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) := by
          have hstepA : ∀ d ∈ Finset.Icc 1 N,
              (∑ e ∈ Finset.Icc 1 N, (if Squarefree d ∧ Squarefree e then
                    (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
                  else 0))
                = (if Squarefree d then (1+Real.log N) * (∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                      1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) else 0) := by
            intro d hd
            by_cases hsf : Squarefree d
            · have h1 : (∑ e ∈ Finset.Icc 1 N, (if Squarefree d ∧ Squarefree e then
                    (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
                  else 0))
                  = ∑ e ∈ Finset.Icc 1 N, (if Squarefree e then
                      (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
                    else 0) :=
                Finset.sum_congr rfl (fun e _ => by simp [hsf])
              have h2 : (∑ e ∈ Finset.Icc 1 N, (if Squarefree e then
                      (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
                    else 0))
                  = (1+Real.log N) * (∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                      1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) := by
                have hpt : ∀ e ∈ Finset.Icc 1 N, (if Squarefree e then
                        (1+Real.log N) / ((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))
                      else 0)
                    = (1+Real.log N) * (if Squarefree e then
                        1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ)) else 0) := by
                  intro e he
                  by_cases hse : Squarefree e
                  · rw [if_pos hse, if_pos hse, mul_one_div]
                  · rw [if_neg hse, if_neg hse, mul_zero]
                rw [Finset.sum_congr rfl (fun e he => hpt e he), ← Finset.mul_sum, ←
                  Finset.sum_filter Squarefree (fun e =>
                    1/((Nat.lcm d e : ℝ)*(Nat.totient d :ℝ)*(Nat.totient e :ℝ)))]
              rw [h1, h2, if_pos hsf]
            · rw [if_neg hsf]
              refine Finset.sum_eq_zero (fun e _ => ?_)
              simp [hsf]
          have hstepB : (∑ d ∈ Finset.Icc 1 N, (if Squarefree d then
                  (1+Real.log N) * (∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                    1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) else 0))
              = (1+Real.log N) * (∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
                  ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                    1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))) := by
            rw [Finset.mul_sum]
            exact (Finset.sum_filter Squarefree (fun d => (1+Real.log N) *
              (∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
                    1/((Nat.lcm d e : ℝ)*(Nat.totient d : ℝ)*(Nat.totient e : ℝ))))).symm
          rw [Finset.sum_congr rfl (fun d hd => hstepA d hd), hstepB]
      _ ≤ (1+Real.log N) * 8 := by
          have hln0 : (0:ℝ) ≤ 1 + Real.log N := by
            have h := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN1)
            linarith
          exact mul_le_mul_of_nonneg_left (tb_lcm_totient_sqfree_sum_le N) hln0
      _ = 8 * (1 + Real.log N) := by ring

/-! ## goldG 函数：乘法骨架与全局上界 -/

noncomputable def goldG (n : ℕ) : ℝ :=
  ∑ k ∈ Nat.divisors n, (k:ℝ)^((3:ℝ)/4) / ((Nat.totient k : ℕ) : ℝ)

theorem goldG_one : goldG 1 = 1 := by
  rw [goldG, Nat.divisors_one, Finset.sum_singleton, Nat.totient_one]
  norm_num

theorem goldG_pos (n : ℕ) (hn : 1 ≤ n) : 0 < goldG n := by
  have hn0 : n ≠ 0 := by omega
  have hdiv : n ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨Nat.dvd_refl n, hn0⟩
  have hterm : 0 < (n:ℝ)^((3:ℝ)/4) / ((Nat.totient n : ℕ) : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
      (by exact_mod_cast (Nat.totient_pos.mpr hn))
  have hnonneg : ∀ k ∈ Nat.divisors n, 0 ≤ (k:ℝ)^((3:ℝ)/4) / ((Nat.totient k : ℕ) : ℝ) := by
    intro k _
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Nat.cast_nonneg _)
  have hle : (n:ℝ)^((3:ℝ)/4) / ((Nat.totient n : ℕ) : ℝ) ≤ goldG n := by
    rw [goldG]
    exact Finset.single_le_sum hnonneg hdiv
  exact lt_of_lt_of_le hterm hle

theorem goldG_prime_pow (p k : ℕ) (hp : Nat.Prime p) :
    goldG (p ^ k)
      = ∑ j ∈ Finset.range (k + 1), ((p ^ j : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ j) : ℕ) : ℝ) := by
  rw [goldG, Nat.divisors_prime_pow hp k, Finset.map_eq_image,
    Function.Embedding.coeFn_mk,
    Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h)]

theorem goldG_prime_pow_succ (p b : ℕ) (hp : Nat.Prime p) :
    goldG (p ^ (b + 1))
      = goldG (p ^ b) + ((p ^ (b + 1) : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ (b + 1)) : ℕ) : ℝ) := by
  rw [goldG_prime_pow p (b + 1) hp, Finset.sum_range_succ, goldG_prime_pow p b hp]

theorem goldG_wt_mul {d e : ℕ} (h : Nat.Coprime d e) :
    (((d * e : ℕ) : ℝ))^((3:ℝ)/4) / ((Nat.totient (d * e) : ℕ) : ℝ)
      = ((d:ℝ)^((3:ℝ)/4) / ((Nat.totient d : ℕ) : ℝ))
        * ((e:ℝ)^((3:ℝ)/4) / ((Nat.totient e : ℕ) : ℝ)) := by
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg e), Nat.totient_mul h,
    Nat.cast_mul]
  field_simp

theorem goldG_mul {m n : ℕ} (h : Nat.Coprime m n) :
    goldG (m * n) = goldG m * goldG n := by
  simp only [goldG, Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image (Nat.Coprime.mul_injOn_divisors h), Finset.sum_product]
  rw [Finset.sum_mul_sum (Nat.divisors m) (Nat.divisors n)
    (fun d => (d:ℝ)^((3:ℝ)/4) / ((Nat.totient d : ℕ) : ℝ))
    (fun e => (e:ℝ)^((3:ℝ)/4) / ((Nat.totient e : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  rw [goldG_wt_mul
    ((h.coprime_dvd_left (Nat.mem_divisors.mp hd).1).coprime_dvd_right (Nat.mem_divisors.mp he).1)]

/-! ### Induction step for prime powers -/

theorem goldG_step (p : ℕ) (hp : Nat.Prime p) (b : ℕ) (M : ℝ)
    (hstep : (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1)
      ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * M * (p:ℝ)^((b:ℝ)/3))
    (hIH : goldG (p ^ b) ≤ M * (p:ℝ)^((b:ℝ)/12)) :
    goldG (p ^ (b + 1)) ≤ M * (p:ℝ)^(((b + 1 : ℕ) : ℝ)/12) := by
  have hr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hphi : ((Nat.totient (p ^ (b + 1)) : ℕ) : ℝ) = (p:ℝ)^b * ((p:ℝ) - 1) := by
    rw [Nat.totient_prime_pow_succ hp b, Nat.cast_mul, Nat.cast_pow]
    have h1 : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [h1]
  have hgexp : ((p ^ (b + 1) : ℕ) : ℝ)^((3:ℝ)/4) = (p:ℝ)^(((b + 1 : ℕ) : ℝ) * ((3:ℝ)/4)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_mul (Nat.cast_nonneg p)]
  have hF3 : ((p ^ (b + 1) : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ (b + 1)) : ℕ) : ℝ)
      = ((p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1)) / (p:ℝ)^((b:ℝ)/4) := by
    rw [hgexp, hphi, ← Real.rpow_natCast, div_mul_eq_div_div, ← Real.rpow_sub hr]
    have he : (((b + 1 : ℕ) : ℝ) * ((3:ℝ)/4)) - (b:ℝ) = (3:ℝ)/4 - (b:ℝ)/4 := by
      push_cast
      ring
    rw [he, Real.rpow_sub hr, div_right_comm]
  have hpos4 : 0 < (p:ℝ)^((b:ℝ)/4) := Real.rpow_pos_of_pos hr _
  have hexp2 : (b:ℝ)/3 - (b:ℝ)/4 = (b:ℝ)/12 := by ring
  have hr43 : (p:ℝ)^((b:ℝ)/3) / (p:ℝ)^((b:ℝ)/4) = (p:ℝ)^((b:ℝ)/12) := by
    rw [← Real.rpow_sub hr, hexp2]
  have hF4 : ((p ^ (b + 1) : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ (b + 1)) : ℕ) : ℝ)
      ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * M * (p:ℝ)^((b:ℝ)/12) := by
    rw [hF3]
    have h1 := div_le_div_of_nonneg_right hstep hpos4.le
    rw [mul_div_assoc, hr43] at h1
    exact h1
  calc goldG (p ^ (b + 1))
      = goldG (p ^ b) + ((p ^ (b + 1) : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ (b + 1)) : ℕ) : ℝ) :=
        goldG_prime_pow_succ p b hp
    _ ≤ M * (p:ℝ)^((b:ℝ)/12) + ((p:ℝ)^((1:ℝ)/12) - 1) * M * (p:ℝ)^((b:ℝ)/12) :=
        by linarith [hF4, hIH]
    _ = M * (p:ℝ)^((b:ℝ)/12) * (p:ℝ)^((1:ℝ)/12) := by ring
    _ = M * (p:ℝ)^((b:ℝ)/12 + (1:ℝ)/12) := by rw [mul_assoc, ← Real.rpow_add hr]
    _ = M * (p:ℝ)^(((b + 1 : ℕ) : ℝ)/12) := by
        rw [show (b:ℝ)/12 + (1:ℝ)/12 = ((b + 1 : ℕ) : ℝ)/12 by push_cast; ring]

theorem goldG_prime_pow_le (p : ℕ) (hp : Nat.Prime p) (M : ℝ) (a₀ : ℕ)
    (ha₀ : 1 ≤ a₀) (hM : 0 ≤ M)
    (hbase : ∀ b : ℕ, 1 ≤ b → b ≤ a₀ → goldG (p ^ b) ≤ M * (p:ℝ)^((b:ℝ)/12))
    (hstep : (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1)
      ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * M * (p:ℝ)^((a₀:ℝ)/3)) :
    ∀ a : ℕ, 1 ≤ a → goldG (p ^ a) ≤ M * (p:ℝ)^((a:ℝ)/12) := by
  have hp1' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha1
    by_cases hle : a ≤ a₀
    · exact hbase a ha1 hle
    · have hagt : a₀ < a := by omega
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have hb1 : 1 ≤ b := by omega
      have hba₀ : a₀ ≤ b := by omega
      have hdiv : (a₀:ℝ)/3 ≤ (b:ℝ)/3 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hba₀) (by norm_num)
      have hexp : (p:ℝ)^((a₀:ℝ)/3) ≤ (p:ℝ)^((b:ℝ)/3) :=
        (Real.rpow_le_rpow_left_iff hp1').mpr hdiv
      have hr12 : 1 ≤ (p:ℝ)^((1:ℝ)/12) := by
        have h := (Real.rpow_le_rpow_left_iff hp1').mpr (show (0:ℝ) ≤ (1:ℝ)/12 by norm_num)
        rwa [Real.rpow_zero] at h
      have hX : 0 ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * M := by
        apply mul_nonneg _ hM
        linarith
      have hstep' : (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1)
          ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * M * (p:ℝ)^((b:ℝ)/3) :=
        le_trans hstep (mul_le_mul_of_nonneg_left hexp hX)
      rw [hb]
      exact goldG_step p hp b M hstep' (ih b (by omega) hb1)

/-! ### Product bound over all prime factors (strong induction on n) -/

theorem goldG_le_prod (c : ℕ → ℝ) (hcn : ∀ q : ℕ, 0 ≤ c q)
    (hloc : ∀ p : ℕ, Nat.Prime p → ∀ a : ℕ, 1 ≤ a → goldG (p ^ a) ≤ c p * (p:ℝ)^((a:ℝ)/12)) :
    ∀ n : ℕ, 1 ≤ n → goldG n ≤ (∏ q ∈ Nat.primeFactors n, c q) * (n:ℝ)^((1:ℝ)/12) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · rw [goldG_one, Nat.primeFactors_one, Finset.prod_empty]
      norm_num
    · have hn1 : m + 2 ≠ 1 := by omega
      have hn0 : m + 2 ≠ 0 := by omega
      have hnpos : 0 < m + 2 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn1
      obtain ⟨a, ha_def⟩ : ∃ a, a = (m + 2).factorization p := ⟨_, rfl⟩
      have ha1 : 1 ≤ a := by
        rw [ha_def]; exact (hp.dvd_iff_one_le_factorization hn0).mp hpdvd
      have hpow : p ^ a ∣ m + 2 := (hp.pow_dvd_iff_le_factorization hn0).mpr (by rw [ha_def])
      have hpa2 : 2 ≤ p ^ a := by
        have h2 : 2 ≤ p := hp.one_lt
        have h3 : p ≤ p ^ a := Nat.le_self_pow (Nat.ne_of_gt ha1) p
        exact le_trans h2 h3
      obtain ⟨m', hm'_def⟩ : ∃ m', m' = (m + 2) / p ^ a := ⟨_, rfl⟩
      have hm1 : 1 ≤ m' := by
        rw [hm'_def]; exact Nat.div_pos (Nat.le_of_dvd hnpos hpow) (Nat.pow_pos hp.pos)
      have hm0 : m' ≠ 0 := Nat.ne_of_gt hm1
      have hmlt : m' < m + 2 := by rw [hm'_def]; exact Nat.div_lt_self hnpos hpa2
      have hmeq : p ^ a * m' = m + 2 := by
        rw [hm'_def, mul_comm]; exact Nat.div_mul_cancel hpow
      have hncop : ¬ p ∣ m' := by
        intro hpm
        obtain ⟨k, hk⟩ := hpm
        have hdvd : p ^ (a + 1) ∣ m + 2 := ⟨k, by rw [← hmeq, hk]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
        rw [ha_def] at hle
        omega
      have hcop : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hncop
      have hcoppow : Nat.Coprime (p ^ a) m' :=
        (Nat.coprime_pow_left_iff (by omega) p m').mpr hcop
      have hnpF : p ∉ Nat.primeFactors m' := fun h => hncop ((Nat.mem_primeFactors.mp h).2.1)
      have hpF : Nat.primeFactors (m + 2) = insert p (Nat.primeFactors m') := by
        rw [← hmeq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_prime_pow (Nat.ne_of_gt ha1) hp, Finset.singleton_union]
      have hIH := ih m' hmlt hm1
      have hloc' := hloc p hp a ha1
      rw [hpF, ← hmeq, goldG_mul hcoppow, Finset.prod_insert hnpF]
      have hsplit : (((p ^ a) * m' : ℕ) : ℝ)^((1:ℝ)/12)
          = ((p:ℝ)^((a:ℝ)/12)) * ((m' : ℕ) : ℝ)^((1:ℝ)/12) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
        rw [show (a:ℝ) * ((1:ℝ)/12) = (a:ℝ)/12 by ring]
      rw [hsplit]
      have hGm : 0 ≤ goldG m' := le_of_lt (goldG_pos m' hm1)
      have hcp : 0 ≤ c p * (p:ℝ)^((a:ℝ)/12) :=
        mul_nonneg (hcn p) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      calc goldG (p ^ a) * goldG m'
          ≤ c p * (p:ℝ)^((a:ℝ)/12) * goldG m' := mul_le_mul_of_nonneg_right hloc' hGm
        _ ≤ c p * (p:ℝ)^((a:ℝ)/12) *
              ((∏ q ∈ Nat.primeFactors m', c q) * ((m' : ℕ) : ℝ)^((1:ℝ)/12)) :=
            mul_le_mul_of_nonneg_left hIH hcp
        _ = (c p * (∏ q ∈ Nat.primeFactors m', c q)) *
              ((p:ℝ)^((a:ℝ)/12) * ((m' : ℕ) : ℝ)^((1:ℝ)/12)) := by ring

/-! ### Tail lemma: φ(u) = u¹³ - u¹² - u⁹ - u + 1 is positive for u ≥ 53^(1/12) -/

private theorem phi13_pos (u : ℝ) (hu : (139:ℝ)/100 ≤ u) :
    0 < u^13 - u^12 - u^9 - u + 1 := by
  have hdiff : ∀ v : ℝ, (139:ℝ)/100 ≤ v → 0 < 13*v^12 - 12*v^11 - 9*v^8 - 1 := by
    intro v hv
    have hp1 : ((139:ℝ)/100)^2 ≤ v^2 := by nlinarith
    have hp3 : ((139:ℝ)/100)^3 ≤ v^3 := by nlinarith [hp1, hv]
    have hp4 : ((139:ℝ)/100)^4 ≤ v^4 := by nlinarith [hp1, hp1]
    have hp8 : ((139:ℝ)/100)^8 ≤ v^8 := by nlinarith [hp4, hp4]
    have h3b : (607:ℝ)/100 ≤ 13 * v - 12 := by nlinarith
    have h5 : ((139:ℝ)/100)^3 * ((607:ℝ)/100) ≤ v^3 * (13*v - 12) := by nlinarith [hp3, h3b]
    have h6 : (730170733:ℝ)/100000000 ≤ v^3 * (13*v - 12) - 9 := by nlinarith [h5]
    have h10 : ((139:ℝ)/100)^8 * ((730170733:ℝ)/100000000) ≤ v^8 * (v^3 * (13*v - 12) - 9) := by
      nlinarith [hp8, h6]
    have h11 : (1:ℝ) < ((139:ℝ)/100)^8 * ((730170733:ℝ)/100000000) := by norm_num
    have h12 : 13*v^12 - 12*v^11 - 9*v^8 - 1 = v^8 * (v^3 * (13*v - 12) - 9) - 1 := by ring
    rw [h12]
    nlinarith [h10, h11]
  have hd : ∀ v : ℝ, deriv (fun w => w^13 - w^12 - w^9 - w + 1) v
      = 13*v^12 - 12*v^11 - 9*v^8 - 1 := by
    intro v
    have hid : HasDerivAt (fun w : ℝ => w) 1 v := hasDerivAt_id' v
    have hfin := (((hid.pow 13).sub (hid.pow 12)).sub (hid.pow 9)).sub hid
    exact ((hfin.add (hasDerivAt_const v 1)).congr_deriv (by ring)).deriv
  have hderiv' : ∀ v ∈ interior (Set.Ici ((139:ℝ)/100)),
      0 < deriv (fun w => w^13 - w^12 - w^9 - w + 1) v := by
    intro v hv
    have hv' : (139:ℝ)/100 < v := by rwa [interior_Ici] at hv
    rw [hd v]
    exact hdiff v (le_of_lt hv')
  have hmono : StrictMonoOn (fun w => w^13 - w^12 - w^9 - w + 1) (Set.Ici ((139:ℝ)/100)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) hderiv'
  have hphi139 : 0 < ((139:ℝ)/100)^13 - ((139:ℝ)/100)^12 - ((139:ℝ)/100)^9 - (139:ℝ)/100 + 1 := by
    norm_num
  rcases eq_or_lt_of_le hu with heq | hlt
  · rw [← heq]; exact hphi139
  · linarith [hphi139, hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hlt)) hlt]

/-! ### ★ : p^(3/4)/(p-1) ≤ p^(1/12) - 1 for p ≥ 53 -/

theorem goldbachStar (p : ℕ) (hp : Nat.Prime p) (h53 : 53 ≤ p) :
    (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1) ≤ (p:ℝ)^((1:ℝ)/12) - 1 := by
  have hr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp34 : (p:ℝ)^((3:ℝ)/4) = ((p:ℝ)^((1:ℝ)/12))^9 := by
    have h1 : ((1:ℝ)/12) * ((9:ℕ):ℝ) = (3:ℝ)/4 := by norm_num
    have h2 : ((p:ℝ)^((1:ℝ)/12))^(((9:ℕ):ℝ)) = ((p:ℝ)^((1:ℝ)/12))^9 := Real.rpow_natCast _ 9
    rw [← h1, Real.rpow_mul (Nat.cast_nonneg p), h2]
  have hu12 : ((p:ℝ)^((1:ℝ)/12))^12 = (p:ℝ) := by
    have h1 : ((1:ℝ)/12) * ((12:ℕ):ℝ) = 1 := by norm_num
    have h2 : ((p:ℝ)^((1:ℝ)/12))^(((12:ℕ):ℝ)) = ((p:ℝ)^((1:ℝ)/12))^12 := Real.rpow_natCast _ 12
    rw [← h2, ← Real.rpow_mul (Nat.cast_nonneg p), h1, Real.rpow_one]
  have h53r : (53:ℝ) ≤ (p:ℝ) := by exact_mod_cast h53
  have h53_139 : (139:ℝ)/100 ≤ (53:ℝ)^((1:ℝ)/12) := by
    have h1 : ((139:ℝ)/100)^((12:ℝ)) ≤ (53:ℝ) := by norm_num
    have h4 : (((139:ℝ)/100)^((12:ℝ)))^((1:ℝ)/12) ≤ (53:ℝ)^((1:ℝ)/12) :=
      Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have hcol : (((139:ℝ)/100)^((12:ℝ)))^((1:ℝ)/12) = (139:ℝ)/100 := by
      have h5 : (12:ℝ) * ((1:ℝ)/12) = 1 := by ring
      rw [← Real.rpow_mul (by norm_num : 0 ≤ ((139:ℝ)/100)), h5, Real.rpow_one]
    rw [hcol] at h4
    exact h4
  have hu53 : (53:ℝ)^((1:ℝ)/12) ≤ (p:ℝ)^((1:ℝ)/12) :=
    Real.rpow_le_rpow (by norm_num) h53r (by norm_num)
  have h139u : (139:ℝ)/100 ≤ (p:ℝ)^((1:ℝ)/12) := le_trans h53_139 hu53
  have hphi : 0 ≤ ((p:ℝ)^((1:ℝ)/12))^13 - ((p:ℝ)^((1:ℝ)/12))^12
      - ((p:ℝ)^((1:ℝ)/12))^9 - (p:ℝ)^((1:ℝ)/12) + 1 :=
    le_of_lt (phi13_pos _ h139u)
  have hfact : ((p:ℝ)^((1:ℝ)/12))^13 - ((p:ℝ)^((1:ℝ)/12))^12 - (p:ℝ)^((1:ℝ)/12) + 1
      = (((p:ℝ)^((1:ℝ)/12)) - 1) * (((p:ℝ)^((1:ℝ)/12))^12 - 1) := by
    ring
  have hstep : ((p:ℝ)^((1:ℝ)/12))^9
      ≤ (((p:ℝ)^((1:ℝ)/12)) - 1) * (((p:ℝ)^((1:ℝ)/12))^12 - 1) := by
    linarith [hphi, hfact]
  have hu12m1 : ((p:ℝ)^((1:ℝ)/12))^12 - 1 = (p:ℝ) - 1 := by rw [hu12]
  have hpos : 0 < ((p:ℝ)^((1:ℝ)/12))^12 - 1 := by linarith [hu12, hp1']
  rw [hp34, ← hu12m1]
  exact (div_le_iff₀ hpos).mpr hstep

/-! ### Tail bound: goldG (p^a) ≤ p^(a/12) for p ≥ 53 -/

theorem goldG_tail (p : ℕ) (hp : Nat.Prime p) (h53 : 53 ≤ p) :
    ∀ a : ℕ, 1 ≤ a → goldG (p ^ a) ≤ (p:ℝ)^((a:ℝ)/12) := by
  have hr12 : 1 ≤ (p:ℝ)^((1:ℝ)/12) := by
    have h : (1:ℝ)^((1:ℝ)/12) ≤ (p:ℝ)^((1:ℝ)/12) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (le_of_lt hp.one_lt)) (by norm_num)
    rwa [Real.one_rpow] at h
  have hr13 : 1 ≤ (p:ℝ)^((1:ℝ)/3) := by
    have h : (1:ℝ)^((1:ℝ)/3) ≤ (p:ℝ)^((1:ℝ)/3) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (le_of_lt hp.one_lt)) (by norm_num)
    rwa [Real.one_rpow] at h
  have hr12pos : 0 ≤ (p:ℝ)^((1:ℝ)/12) - 1 := by linarith [hr12]
  have hbase : ∀ b : ℕ, 1 ≤ b → b ≤ 1 → goldG (p ^ b) ≤ 1 * (p:ℝ)^((b:ℝ)/12) := by
    intro b hb1 hb0
    have hb : b = 1 := by omega
    subst hb
    rw [goldG_prime_pow p 1 hp, Finset.sum_range_succ, Finset.sum_range_one, one_mul]
    have h0 : ((p ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ 0) : ℕ) : ℝ) = 1 := by
      rw [Nat.pow_zero, Nat.totient_one]
      norm_num
    have h1 : ((p ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ 1) : ℕ) : ℝ)
        = (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1) := by
      have e1 : ((p ^ 1 : ℕ) : ℝ) = (p:ℝ) := by simp
      have e2 : (Nat.totient (p ^ 1) : ℕ) = p - 1 := by rw [Nat.pow_one, Nat.totient_prime hp]
      rw [e1, e2, Nat.cast_sub (by omega)]
      norm_num
    rw [h0, h1]
    push_cast
    linarith [goldbachStar p hp h53]
  have hstep : (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1)
      ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * 1 * (p:ℝ)^((1:ℝ)/3) := by
    calc (p:ℝ)^((3:ℝ)/4) / ((p:ℝ) - 1) ≤ (p:ℝ)^((1:ℝ)/12) - 1 := goldbachStar p hp h53
      _ = ((p:ℝ)^((1:ℝ)/12) - 1) * 1 := by ring
      _ ≤ ((p:ℝ)^((1:ℝ)/12) - 1) * (p:ℝ)^((1:ℝ)/3) := mul_le_mul_of_nonneg_left hr13 hr12pos
      _ = ((p:ℝ)^((1:ℝ)/12) - 1) * 1 * (p:ℝ)^((1:ℝ)/3) := by ring
  intro a ha
  have key := goldG_prime_pow_le p hp 1 1 (by norm_num) (by norm_num) hbase hstep
  have h := key a ha
  rwa [one_mul] at h

/-! ### rpow bridges for the finite goldG table -/

theorem rpow_fourth_mul_le {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) (h : x ≤ H ^ 4) (k : ℕ) :
    x ^ (((k:ℕ):ℝ) / 4) ≤ H ^ k := by
  have hp14 : x ^ ((1:ℝ)/4) ≤ H := by
    have h1 : x ^ ((1:ℝ)/4) ≤ (H ^ 4) ^ ((1:ℝ)/4) := Real.rpow_le_rpow hx h (by norm_num)
    have h2 : (H ^ 4) ^ ((1:ℝ)/4) = H := by
      rw [← Real.rpow_natCast H 4, ← Real.rpow_mul hH,
        show ((4:ℕ):ℝ) * ((1:ℝ)/4) = 1 by norm_num, Real.rpow_one]
    rw [h2] at h1
    exact h1
  have hsplit : x ^ (((k:ℕ):ℝ)/4) = (x ^ ((1:ℝ)/4)) ^ k := by
    rw [show ((k:ℕ):ℝ)/4 = ((1:ℝ)/4) * ((k:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul hx, Real.rpow_natCast]
  rw [hsplit]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx _) hp14 k

theorem le_rpow_twelfth (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (h : x ^ 12 ≤ y) : x ≤ y ^ ((1:ℝ)/12) := by
  have h1 : (x ^ 12) ^ ((1:ℝ)/12) ≤ y ^ ((1:ℝ)/12) :=
    Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num)
  have h2 : (x ^ 12) ^ ((1:ℝ)/12) = x := by
    rw [← Real.rpow_natCast x 12, ← Real.rpow_mul hx,
      show ((12:ℕ):ℝ) * ((1:ℝ)/12) = 1 by norm_num, Real.rpow_one]
  rw [← h2]
  exact h1

theorem rpow_inv_twelve (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((1:ℝ)/12)) ^ k = x ^ (((k:ℕ):ℝ) / 12) := by
  rw [← Real.rpow_natCast (x ^ ((1:ℝ)/12)) k, ← Real.rpow_mul hx,
    show ((1:ℝ)/12) * ((k:ℕ):ℝ) = ((k:ℕ):ℝ) / 12 by push_cast; ring]

theorem goldG_term_le (p i : ℕ) (hp : Nat.Prime p) (hi : 1 ≤ i) (H : ℝ) (hH : 0 ≤ H)
    (h4 : (p:ℝ) ≤ H ^ 4) :
    ((p ^ i : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (p ^ i) : ℕ) : ℝ)
      ≤ H ^ (3 * i) / ((p ^ (i - 1) * (p - 1) : ℕ) : ℝ) := by
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  subst hj
  have hden : ((Nat.totient (p ^ (j + 1)) : ℕ) : ℝ) = ((p ^ j * (p - 1) : ℕ) : ℝ) := by
    rw [Nat.totient_prime_pow_succ hp j]
  rw [hden]
  have hppos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hdenpos : 0 < ((p ^ j * (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.one_lt; omega)
  have hnum : ((p ^ (j + 1) : ℕ) : ℝ)^((3:ℝ)/4) = (p:ℝ)^(((j + 1:ℕ):ℝ) * ((3:ℝ)/4)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_mul (Nat.cast_nonneg p)]
  have hsplit : (p:ℝ)^(((j + 1:ℕ):ℝ) * ((3:ℝ)/4)) = ((p:ℝ)^((1:ℝ)/4))^((3 * (j + 1):ℕ)) := by
    have e1 : (p:ℝ)^(((j + 1:ℕ):ℝ) * ((3:ℝ)/4)) = (p:ℝ)^(((1:ℝ)/4) * ((3 * (j + 1):ℕ):ℝ)) := by
      rw [show ((j + 1:ℕ):ℝ) * ((3:ℝ)/4) = ((1:ℝ)/4) * ((3 * (j + 1):ℕ):ℝ) by push_cast; ring]
    rw [e1, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hp14 : (p:ℝ)^((1:ℝ)/4) ≤ H := by
    have h1 : (p:ℝ)^((1:ℝ)/4) ≤ (H ^ 4)^((1:ℝ)/4) := Real.rpow_le_rpow hppos.le h4 (by norm_num)
    have h2 : (H ^ 4)^((1:ℝ)/4) = H := by
      rw [← Real.rpow_natCast H 4, ← Real.rpow_mul hH,
        show ((4:ℕ):ℝ) * ((1:ℝ)/4) = 1 by norm_num, Real.rpow_one]
    rw [h2] at h1
    exact h1
  have hpow : ((p:ℝ)^((1:ℝ)/4))^((3 * (j + 1):ℕ)) ≤ H^((3 * (j + 1):ℕ)) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hppos.le _) hp14 (3 * (j + 1))
  calc ((p ^ (j + 1) : ℕ) : ℝ)^((3:ℝ)/4) / ((p ^ j * (p - 1) : ℕ) : ℝ)
      = (p:ℝ)^(((j + 1:ℕ):ℝ) * ((3:ℝ)/4)) / ((p ^ j * (p - 1) : ℕ) : ℝ) := by rw [hnum]
    _ = ((p:ℝ)^((1:ℝ)/4))^((3 * (j + 1):ℕ)) / ((p ^ j * (p - 1) : ℕ) : ℝ) := by rw [hsplit]
    _ ≤ H^((3 * (j + 1):ℕ)) / ((p ^ j * (p - 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hpow hdenpos.le

theorem goldG_chk_2_1 :
    goldG (2 ^ 1) ≤ ((563:ℝ)/100) * (2:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 1 ≤ (2:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 1) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_2_2 :
    goldG (2 ^ 2) ≤ ((563:ℝ)/100) * (2:ℝ)^(((2:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 2 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h2 : ((2 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 2) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*2) / ((2 ^ (2-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 2 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*2) / (((2 ^ (2-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 2) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 2 ≤ (2:ℝ)^(((2:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 2]
    exact pow_le_pow_left₀ (by norm_num) hlo12 2
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 2) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((2:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_2_3 :
    goldG (2 ^ 3) ≤ ((563:ℝ)/100) * (2:ℝ)^(((3:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 3 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h2 : ((2 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 2) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*2) / ((2 ^ (2-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 2 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h3 : ((2 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 3) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*3) / ((2 ^ (3-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 3 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*2) / (((2 ^ (2-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*3) / (((2 ^ (3-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 3) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 3 ≤ (2:ℝ)^(((3:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 3]
    exact pow_le_pow_left₀ (by norm_num) hlo12 3
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 3) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((3:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_2_4 :
    goldG (2 ^ 4) ≤ ((563:ℝ)/100) * (2:ℝ)^(((4:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 4 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h2 : ((2 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 2) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*2) / ((2 ^ (2-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 2 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h3 : ((2 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 3) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*3) / ((2 ^ (3-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 3 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h4 : ((2 ^ 4 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 4) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*4) / ((2 ^ (4-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 4 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*2) / (((2 ^ (2-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*3) / (((2 ^ (3-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*4) / (((2 ^ (4-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 4) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 4 ≤ (2:ℝ)^(((4:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 4]
    exact pow_le_pow_left₀ (by norm_num) hlo12 4
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 4) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((4:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_2_5 :
    goldG (2 ^ 5) ≤ ((563:ℝ)/100) * (2:ℝ)^(((5:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 5 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h2 : ((2 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 2) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*2) / ((2 ^ (2-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 2 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h3 : ((2 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 3) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*3) / ((2 ^ (3-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 3 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h4 : ((2 ^ 4 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 4) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*4) / ((2 ^ (4-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 4 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h5 : ((2 ^ 5 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 5) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*5) / ((2 ^ (5-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 5 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*2) / (((2 ^ (2-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*3) / (((2 ^ (3-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*4) / (((2 ^ (4-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*5) / (((2 ^ (5-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 5) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 5 ≤ (2:ℝ)^(((5:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 5]
    exact pow_le_pow_left₀ (by norm_num) hlo12 5
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 5) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((5:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_2_6 :
    goldG (2 ^ 6) ≤ ((563:ℝ)/100) * (2:ℝ)^(((6:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 6 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h2 : ((2 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 2) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*2) / ((2 ^ (2-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 2 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h3 : ((2 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 3) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*3) / ((2 ^ (3-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 3 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h4 : ((2 ^ 4 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 4) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*4) / ((2 ^ (4-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 4 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h5 : ((2 ^ 5 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 5) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*5) / ((2 ^ (5-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 5 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h6 : ((2 ^ 6 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 6) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*6) / ((2 ^ (6-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 6 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*2) / (((2 ^ (2-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*3) / (((2 ^ (3-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*4) / (((2 ^ (4-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*5) / (((2 ^ (5-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*6) / (((2 ^ (6-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 6) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 6 ≤ (2:ℝ)^(((6:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 6]
    exact pow_le_pow_left₀ (by norm_num) hlo12 6
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 6) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((6:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_2_7 :
    goldG (2 ^ 7) ≤ ((563:ℝ)/100) * (2:ℝ)^(((7:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 2 := by decide
  rw [goldG_prime_pow 2 7 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((2 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((2 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 1) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*1) / ((2 ^ (1-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 1 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h2 : ((2 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 2) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*2) / ((2 ^ (2-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 2 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h3 : ((2 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 3) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*3) / ((2 ^ (3-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 3 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h4 : ((2 ^ 4 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 4) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*4) / ((2 ^ (4-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 4 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h5 : ((2 ^ 5 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 5) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*5) / ((2 ^ (5-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 5 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h6 : ((2 ^ 6 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 6) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*6) / ((2 ^ (6-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 6 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have h7 : ((2 ^ 7 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (2 ^ 7) : ℕ) : ℝ)
      ≤ (((118921:ℝ)/100000))^(3*7) / ((2 ^ (7-1) * (2-1) : ℕ) : ℝ) :=
    goldG_term_le 2 7 hp (by norm_num) (((118921:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((118921:ℝ)/100000))^(3*1) / (((2 ^ (1-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*2) / (((2 ^ (2-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*3) / (((2 ^ (3-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*4) / (((2 ^ (4-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*5) / (((2 ^ (5-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*6) / (((2 ^ (6-1) * (2-1) : ℕ) : ℝ)) + (((118921:ℝ)/100000))^(3*7) / (((2 ^ (7-1) * (2-1) : ℕ) : ℝ)) ≤ ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 7) := by norm_num
  have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
  have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
  have hlo : (((52973:ℝ)/50000)) ^ 7 ≤ (2:ℝ)^(((7:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (2:ℝ) (by norm_num) 7]
    exact pow_le_pow_left₀ (by norm_num) hlo12 7
  have hfin : ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 7) ≤ ((563:ℝ)/100) * ((2:ℝ)^(((7:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_3_1 :
    goldG (3 ^ 1) ≤ ((289:ℝ)/100) * (3:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 3 := by decide
  rw [goldG_prime_pow 3 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((3 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((3 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 1) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*1) / ((3 ^ (1-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 1 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((16451:ℝ)/12500))^(3*1) / (((3 ^ (1-1) * (3-1) : ℕ) : ℝ)) ≤ ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((289:ℝ)/100) := by norm_num
  have hlo12 : ((109587:ℝ)/100000) ≤ (3:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((109587:ℝ)/100000)) (by norm_num) (3:ℝ) (by norm_num)
  have hlo : (((109587:ℝ)/100000)) ^ 1 ≤ (3:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (3:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 1) ≤ ((289:ℝ)/100) * ((3:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_3_2 :
    goldG (3 ^ 2) ≤ ((289:ℝ)/100) * (3:ℝ)^(((2:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 3 := by decide
  rw [goldG_prime_pow 3 2 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((3 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((3 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 1) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*1) / ((3 ^ (1-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 1 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have h2 : ((3 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 2) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*2) / ((3 ^ (2-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 2 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((16451:ℝ)/12500))^(3*1) / (((3 ^ (1-1) * (3-1) : ℕ) : ℝ)) + (((16451:ℝ)/12500))^(3*2) / (((3 ^ (2-1) * (3-1) : ℕ) : ℝ)) ≤ ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 2) := by norm_num
  have hMpos : 0 ≤ ((289:ℝ)/100) := by norm_num
  have hlo12 : ((109587:ℝ)/100000) ≤ (3:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((109587:ℝ)/100000)) (by norm_num) (3:ℝ) (by norm_num)
  have hlo : (((109587:ℝ)/100000)) ^ 2 ≤ (3:ℝ)^(((2:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (3:ℝ) (by norm_num) 2]
    exact pow_le_pow_left₀ (by norm_num) hlo12 2
  have hfin : ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 2) ≤ ((289:ℝ)/100) * ((3:ℝ)^(((2:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_3_3 :
    goldG (3 ^ 3) ≤ ((289:ℝ)/100) * (3:ℝ)^(((3:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 3 := by decide
  rw [goldG_prime_pow 3 3 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((3 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((3 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 1) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*1) / ((3 ^ (1-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 1 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have h2 : ((3 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 2) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*2) / ((3 ^ (2-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 2 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have h3 : ((3 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 3) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*3) / ((3 ^ (3-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 3 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((16451:ℝ)/12500))^(3*1) / (((3 ^ (1-1) * (3-1) : ℕ) : ℝ)) + (((16451:ℝ)/12500))^(3*2) / (((3 ^ (2-1) * (3-1) : ℕ) : ℝ)) + (((16451:ℝ)/12500))^(3*3) / (((3 ^ (3-1) * (3-1) : ℕ) : ℝ)) ≤ ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 3) := by norm_num
  have hMpos : 0 ≤ ((289:ℝ)/100) := by norm_num
  have hlo12 : ((109587:ℝ)/100000) ≤ (3:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((109587:ℝ)/100000)) (by norm_num) (3:ℝ) (by norm_num)
  have hlo : (((109587:ℝ)/100000)) ^ 3 ≤ (3:ℝ)^(((3:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (3:ℝ) (by norm_num) 3]
    exact pow_le_pow_left₀ (by norm_num) hlo12 3
  have hfin : ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 3) ≤ ((289:ℝ)/100) * ((3:ℝ)^(((3:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_3_4 :
    goldG (3 ^ 4) ≤ ((289:ℝ)/100) * (3:ℝ)^(((4:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 3 := by decide
  rw [goldG_prime_pow 3 4 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((3 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((3 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 1) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*1) / ((3 ^ (1-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 1 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have h2 : ((3 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 2) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*2) / ((3 ^ (2-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 2 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have h3 : ((3 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 3) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*3) / ((3 ^ (3-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 3 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have h4 : ((3 ^ 4 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (3 ^ 4) : ℕ) : ℝ)
      ≤ (((16451:ℝ)/12500))^(3*4) / ((3 ^ (4-1) * (3-1) : ℕ) : ℝ) :=
    goldG_term_le 3 4 hp (by norm_num) (((16451:ℝ)/12500)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((16451:ℝ)/12500))^(3*1) / (((3 ^ (1-1) * (3-1) : ℕ) : ℝ)) + (((16451:ℝ)/12500))^(3*2) / (((3 ^ (2-1) * (3-1) : ℕ) : ℝ)) + (((16451:ℝ)/12500))^(3*3) / (((3 ^ (3-1) * (3-1) : ℕ) : ℝ)) + (((16451:ℝ)/12500))^(3*4) / (((3 ^ (4-1) * (3-1) : ℕ) : ℝ)) ≤ ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 4) := by norm_num
  have hMpos : 0 ≤ ((289:ℝ)/100) := by norm_num
  have hlo12 : ((109587:ℝ)/100000) ≤ (3:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((109587:ℝ)/100000)) (by norm_num) (3:ℝ) (by norm_num)
  have hlo : (((109587:ℝ)/100000)) ^ 4 ≤ (3:ℝ)^(((4:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (3:ℝ) (by norm_num) 4]
    exact pow_le_pow_left₀ (by norm_num) hlo12 4
  have hfin : ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 4) ≤ ((289:ℝ)/100) * ((3:ℝ)^(((4:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_5_1 :
    goldG (5 ^ 1) ≤ ((93:ℝ)/50) * (5:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 5 := by decide
  rw [goldG_prime_pow 5 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((5 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((5 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 1) : ℕ) : ℝ)
      ≤ (((29907:ℝ)/20000))^(3*1) / ((5 ^ (1-1) * (5-1) : ℕ) : ℝ) :=
    goldG_term_le 5 1 hp (by norm_num) (((29907:ℝ)/20000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((29907:ℝ)/20000))^(3*1) / (((5 ^ (1-1) * (5-1) : ℕ) : ℝ)) ≤ ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((93:ℝ)/50) := by norm_num
  have hlo12 : ((7147:ℝ)/6250) ≤ (5:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((7147:ℝ)/6250)) (by norm_num) (5:ℝ) (by norm_num)
  have hlo : (((7147:ℝ)/6250)) ^ 1 ≤ (5:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (5:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 1) ≤ ((93:ℝ)/50) * ((5:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_5_2 :
    goldG (5 ^ 2) ≤ ((93:ℝ)/50) * (5:ℝ)^(((2:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 5 := by decide
  rw [goldG_prime_pow 5 2 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((5 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((5 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 1) : ℕ) : ℝ)
      ≤ (((29907:ℝ)/20000))^(3*1) / ((5 ^ (1-1) * (5-1) : ℕ) : ℝ) :=
    goldG_term_le 5 1 hp (by norm_num) (((29907:ℝ)/20000)) (by norm_num) (by norm_num)
  have h2 : ((5 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 2) : ℕ) : ℝ)
      ≤ (((29907:ℝ)/20000))^(3*2) / ((5 ^ (2-1) * (5-1) : ℕ) : ℝ) :=
    goldG_term_le 5 2 hp (by norm_num) (((29907:ℝ)/20000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((29907:ℝ)/20000))^(3*1) / (((5 ^ (1-1) * (5-1) : ℕ) : ℝ)) + (((29907:ℝ)/20000))^(3*2) / (((5 ^ (2-1) * (5-1) : ℕ) : ℝ)) ≤ ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 2) := by norm_num
  have hMpos : 0 ≤ ((93:ℝ)/50) := by norm_num
  have hlo12 : ((7147:ℝ)/6250) ≤ (5:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((7147:ℝ)/6250)) (by norm_num) (5:ℝ) (by norm_num)
  have hlo : (((7147:ℝ)/6250)) ^ 2 ≤ (5:ℝ)^(((2:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (5:ℝ) (by norm_num) 2]
    exact pow_le_pow_left₀ (by norm_num) hlo12 2
  have hfin : ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 2) ≤ ((93:ℝ)/50) * ((5:ℝ)^(((2:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_5_3 :
    goldG (5 ^ 3) ≤ ((93:ℝ)/50) * (5:ℝ)^(((3:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 5 := by decide
  rw [goldG_prime_pow 5 3 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((5 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((5 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 1) : ℕ) : ℝ)
      ≤ (((29907:ℝ)/20000))^(3*1) / ((5 ^ (1-1) * (5-1) : ℕ) : ℝ) :=
    goldG_term_le 5 1 hp (by norm_num) (((29907:ℝ)/20000)) (by norm_num) (by norm_num)
  have h2 : ((5 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 2) : ℕ) : ℝ)
      ≤ (((29907:ℝ)/20000))^(3*2) / ((5 ^ (2-1) * (5-1) : ℕ) : ℝ) :=
    goldG_term_le 5 2 hp (by norm_num) (((29907:ℝ)/20000)) (by norm_num) (by norm_num)
  have h3 : ((5 ^ 3 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (5 ^ 3) : ℕ) : ℝ)
      ≤ (((29907:ℝ)/20000))^(3*3) / ((5 ^ (3-1) * (5-1) : ℕ) : ℝ) :=
    goldG_term_le 5 3 hp (by norm_num) (((29907:ℝ)/20000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((29907:ℝ)/20000))^(3*1) / (((5 ^ (1-1) * (5-1) : ℕ) : ℝ)) + (((29907:ℝ)/20000))^(3*2) / (((5 ^ (2-1) * (5-1) : ℕ) : ℝ)) + (((29907:ℝ)/20000))^(3*3) / (((5 ^ (3-1) * (5-1) : ℕ) : ℝ)) ≤ ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 3) := by norm_num
  have hMpos : 0 ≤ ((93:ℝ)/50) := by norm_num
  have hlo12 : ((7147:ℝ)/6250) ≤ (5:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((7147:ℝ)/6250)) (by norm_num) (5:ℝ) (by norm_num)
  have hlo : (((7147:ℝ)/6250)) ^ 3 ≤ (5:ℝ)^(((3:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (5:ℝ) (by norm_num) 3]
    exact pow_le_pow_left₀ (by norm_num) hlo12 3
  have hfin : ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 3) ≤ ((93:ℝ)/50) * ((5:ℝ)^(((3:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_7_1 :
    goldG (7 ^ 1) ≤ ((157:ℝ)/100) * (7:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 7 := by decide
  rw [goldG_prime_pow 7 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((7 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (7 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((7 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (7 ^ 1) : ℕ) : ℝ)
      ≤ (((81329:ℝ)/50000))^(3*1) / ((7 ^ (1-1) * (7-1) : ℕ) : ℝ) :=
    goldG_term_le 7 1 hp (by norm_num) (((81329:ℝ)/50000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((81329:ℝ)/50000))^(3*1) / (((7 ^ (1-1) * (7-1) : ℕ) : ℝ)) ≤ ((157:ℝ)/100) * ((((29401:ℝ)/25000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((157:ℝ)/100) := by norm_num
  have hlo12 : ((29401:ℝ)/25000) ≤ (7:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((29401:ℝ)/25000)) (by norm_num) (7:ℝ) (by norm_num)
  have hlo : (((29401:ℝ)/25000)) ^ 1 ≤ (7:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (7:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((157:ℝ)/100) * ((((29401:ℝ)/25000)) ^ 1) ≤ ((157:ℝ)/100) * ((7:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_7_2 :
    goldG (7 ^ 2) ≤ ((157:ℝ)/100) * (7:ℝ)^(((2:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 7 := by decide
  rw [goldG_prime_pow 7 2 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((7 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (7 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((7 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (7 ^ 1) : ℕ) : ℝ)
      ≤ (((81329:ℝ)/50000))^(3*1) / ((7 ^ (1-1) * (7-1) : ℕ) : ℝ) :=
    goldG_term_le 7 1 hp (by norm_num) (((81329:ℝ)/50000)) (by norm_num) (by norm_num)
  have h2 : ((7 ^ 2 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (7 ^ 2) : ℕ) : ℝ)
      ≤ (((81329:ℝ)/50000))^(3*2) / ((7 ^ (2-1) * (7-1) : ℕ) : ℝ) :=
    goldG_term_le 7 2 hp (by norm_num) (((81329:ℝ)/50000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((81329:ℝ)/50000))^(3*1) / (((7 ^ (1-1) * (7-1) : ℕ) : ℝ)) + (((81329:ℝ)/50000))^(3*2) / (((7 ^ (2-1) * (7-1) : ℕ) : ℝ)) ≤ ((157:ℝ)/100) * ((((29401:ℝ)/25000)) ^ 2) := by norm_num
  have hMpos : 0 ≤ ((157:ℝ)/100) := by norm_num
  have hlo12 : ((29401:ℝ)/25000) ≤ (7:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((29401:ℝ)/25000)) (by norm_num) (7:ℝ) (by norm_num)
  have hlo : (((29401:ℝ)/25000)) ^ 2 ≤ (7:ℝ)^(((2:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (7:ℝ) (by norm_num) 2]
    exact pow_le_pow_left₀ (by norm_num) hlo12 2
  have hfin : ((157:ℝ)/100) * ((((29401:ℝ)/25000)) ^ 2) ≤ ((157:ℝ)/100) * ((7:ℝ)^(((2:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_11_1 :
    goldG (11 ^ 1) ≤ ((33:ℝ)/25) * (11:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 11 := by decide
  rw [goldG_prime_pow 11 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((11 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (11 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((11 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (11 ^ 1) : ℕ) : ℝ)
      ≤ (((182117:ℝ)/100000))^(3*1) / ((11 ^ (1-1) * (11-1) : ℕ) : ℝ) :=
    goldG_term_le 11 1 hp (by norm_num) (((182117:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((182117:ℝ)/100000))^(3*1) / (((11 ^ (1-1) * (11-1) : ℕ) : ℝ)) ≤ ((33:ℝ)/25) * ((((61059:ℝ)/50000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((33:ℝ)/25) := by norm_num
  have hlo12 : ((61059:ℝ)/50000) ≤ (11:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((61059:ℝ)/50000)) (by norm_num) (11:ℝ) (by norm_num)
  have hlo : (((61059:ℝ)/50000)) ^ 1 ≤ (11:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (11:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((33:ℝ)/25) * ((((61059:ℝ)/50000)) ^ 1) ≤ ((33:ℝ)/25) * ((11:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_13_1 :
    goldG (13 ^ 1) ≤ ((127:ℝ)/100) * (13:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 13 := by decide
  rw [goldG_prime_pow 13 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((13 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (13 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((13 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (13 ^ 1) : ℕ) : ℝ)
      ≤ (((189883:ℝ)/100000))^(3*1) / ((13 ^ (1-1) * (13-1) : ℕ) : ℝ) :=
    goldG_term_le 13 1 hp (by norm_num) (((189883:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((189883:ℝ)/100000))^(3*1) / (((13 ^ (1-1) * (13-1) : ℕ) : ℝ)) ≤ ((127:ℝ)/100) * ((((12383:ℝ)/10000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((127:ℝ)/100) := by norm_num
  have hlo12 : ((12383:ℝ)/10000) ≤ (13:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((12383:ℝ)/10000)) (by norm_num) (13:ℝ) (by norm_num)
  have hlo : (((12383:ℝ)/10000)) ^ 1 ≤ (13:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (13:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((127:ℝ)/100) * ((((12383:ℝ)/10000)) ^ 1) ≤ ((127:ℝ)/100) * ((13:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_17_1 :
    goldG (17 ^ 1) ≤ ((121:ℝ)/100) * (17:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 17 := by decide
  rw [goldG_prime_pow 17 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((17 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (17 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((17 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (17 ^ 1) : ℕ) : ℝ)
      ≤ (((40611:ℝ)/20000))^(3*1) / ((17 ^ (1-1) * (17-1) : ℕ) : ℝ) :=
    goldG_term_le 17 1 hp (by norm_num) (((40611:ℝ)/20000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((40611:ℝ)/20000))^(3*1) / (((17 ^ (1-1) * (17-1) : ℕ) : ℝ)) ≤ ((121:ℝ)/100) * ((((12663:ℝ)/10000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((121:ℝ)/100) := by norm_num
  have hlo12 : ((12663:ℝ)/10000) ≤ (17:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((12663:ℝ)/10000)) (by norm_num) (17:ℝ) (by norm_num)
  have hlo : (((12663:ℝ)/10000)) ^ 1 ≤ (17:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (17:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((121:ℝ)/100) * ((((12663:ℝ)/10000)) ^ 1) ≤ ((121:ℝ)/100) * ((17:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_19_1 :
    goldG (19 ^ 1) ≤ ((59:ℝ)/50) * (19:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 19 := by decide
  rw [goldG_prime_pow 19 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((19 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (19 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((19 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (19 ^ 1) : ℕ) : ℝ)
      ≤ (((10439:ℝ)/5000))^(3*1) / ((19 ^ (1-1) * (19-1) : ℕ) : ℝ) :=
    goldG_term_le 19 1 hp (by norm_num) (((10439:ℝ)/5000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((10439:ℝ)/5000))^(3*1) / (((19 ^ (1-1) * (19-1) : ℕ) : ℝ)) ≤ ((59:ℝ)/50) * ((((127809:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((59:ℝ)/50) := by norm_num
  have hlo12 : ((127809:ℝ)/100000) ≤ (19:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((127809:ℝ)/100000)) (by norm_num) (19:ℝ) (by norm_num)
  have hlo : (((127809:ℝ)/100000)) ^ 1 ≤ (19:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (19:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((59:ℝ)/50) * ((((127809:ℝ)/100000)) ^ 1) ≤ ((59:ℝ)/50) * ((19:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_23_1 :
    goldG (23 ^ 1) ≤ ((57:ℝ)/50) * (23:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 23 := by decide
  rw [goldG_prime_pow 23 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((23 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (23 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((23 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (23 ^ 1) : ℕ) : ℝ)
      ≤ (((109497:ℝ)/50000))^(3*1) / ((23 ^ (1-1) * (23-1) : ℕ) : ℝ) :=
    goldG_term_le 23 1 hp (by norm_num) (((109497:ℝ)/50000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((109497:ℝ)/50000))^(3*1) / (((23 ^ (1-1) * (23-1) : ℕ) : ℝ)) ≤ ((57:ℝ)/50) * ((((6493:ℝ)/5000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((57:ℝ)/50) := by norm_num
  have hlo12 : ((6493:ℝ)/5000) ≤ (23:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((6493:ℝ)/5000)) (by norm_num) (23:ℝ) (by norm_num)
  have hlo : (((6493:ℝ)/5000)) ^ 1 ≤ (23:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (23:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((57:ℝ)/50) * ((((6493:ℝ)/5000)) ^ 1) ≤ ((57:ℝ)/50) * ((23:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_29_1 :
    goldG (29 ^ 1) ≤ ((11:ℝ)/10) * (29:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 29 := by decide
  rw [goldG_prime_pow 29 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((29 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (29 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((29 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (29 ^ 1) : ℕ) : ℝ)
      ≤ (((11603:ℝ)/5000))^(3*1) / ((29 ^ (1-1) * (29-1) : ℕ) : ℝ) :=
    goldG_term_le 29 1 hp (by norm_num) (((11603:ℝ)/5000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((11603:ℝ)/5000))^(3*1) / (((29 ^ (1-1) * (29-1) : ℕ) : ℝ)) ≤ ((11:ℝ)/10) * ((((132393:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((11:ℝ)/10) := by norm_num
  have hlo12 : ((132393:ℝ)/100000) ≤ (29:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((132393:ℝ)/100000)) (by norm_num) (29:ℝ) (by norm_num)
  have hlo : (((132393:ℝ)/100000)) ^ 1 ≤ (29:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (29:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((11:ℝ)/10) * ((((132393:ℝ)/100000)) ^ 1) ≤ ((11:ℝ)/10) * ((29:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_31_1 :
    goldG (31 ^ 1) ≤ ((109:ℝ)/100) * (31:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 31 := by decide
  rw [goldG_prime_pow 31 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((31 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (31 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((31 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (31 ^ 1) : ℕ) : ℝ)
      ≤ (((117981:ℝ)/50000))^(3*1) / ((31 ^ (1-1) * (31-1) : ℕ) : ℝ) :=
    goldG_term_le 31 1 hp (by norm_num) (((117981:ℝ)/50000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((117981:ℝ)/50000))^(3*1) / (((31 ^ (1-1) * (31-1) : ℕ) : ℝ)) ≤ ((109:ℝ)/100) * ((((133131:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((109:ℝ)/100) := by norm_num
  have hlo12 : ((133131:ℝ)/100000) ≤ (31:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((133131:ℝ)/100000)) (by norm_num) (31:ℝ) (by norm_num)
  have hlo : (((133131:ℝ)/100000)) ^ 1 ≤ (31:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (31:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((109:ℝ)/100) * ((((133131:ℝ)/100000)) ^ 1) ≤ ((109:ℝ)/100) * ((31:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_37_1 :
    goldG (37 ^ 1) ≤ ((21:ℝ)/20) * (37:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 37 := by decide
  rw [goldG_prime_pow 37 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((37 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (37 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((37 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (37 ^ 1) : ℕ) : ℝ)
      ≤ (((246633:ℝ)/100000))^(3*1) / ((37 ^ (1-1) * (37-1) : ℕ) : ℝ) :=
    goldG_term_le 37 1 hp (by norm_num) (((246633:ℝ)/100000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((246633:ℝ)/100000))^(3*1) / (((37 ^ (1-1) * (37-1) : ℕ) : ℝ)) ≤ ((21:ℝ)/20) * ((((33777:ℝ)/25000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((21:ℝ)/20) := by norm_num
  have hlo12 : ((33777:ℝ)/25000) ≤ (37:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((33777:ℝ)/25000)) (by norm_num) (37:ℝ) (by norm_num)
  have hlo : (((33777:ℝ)/25000)) ^ 1 ≤ (37:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (37:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((21:ℝ)/20) * ((((33777:ℝ)/25000)) ^ 1) ≤ ((21:ℝ)/20) * ((37:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_41_1 :
    goldG (41 ^ 1) ≤ ((26:ℝ)/25) * (41:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 41 := by decide
  rw [goldG_prime_pow 41 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((41 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (41 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((41 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (41 ^ 1) : ℕ) : ℝ)
      ≤ (((63261:ℝ)/25000))^(3*1) / ((41 ^ (1-1) * (41-1) : ℕ) : ℝ) :=
    goldG_term_le 41 1 hp (by norm_num) (((63261:ℝ)/25000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((63261:ℝ)/25000))^(3*1) / (((41 ^ (1-1) * (41-1) : ℕ) : ℝ)) ≤ ((26:ℝ)/25) * ((((136269:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((26:ℝ)/25) := by norm_num
  have hlo12 : ((136269:ℝ)/100000) ≤ (41:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((136269:ℝ)/100000)) (by norm_num) (41:ℝ) (by norm_num)
  have hlo : (((136269:ℝ)/100000)) ^ 1 ≤ (41:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (41:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((26:ℝ)/25) * ((((136269:ℝ)/100000)) ^ 1) ≤ ((26:ℝ)/25) * ((41:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_43_1 :
    goldG (43 ^ 1) ≤ ((103:ℝ)/100) * (43:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 43 := by decide
  rw [goldG_prime_pow 43 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((43 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (43 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((43 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (43 ^ 1) : ℕ) : ℝ)
      ≤ (((10243:ℝ)/4000))^(3*1) / ((43 ^ (1-1) * (43-1) : ℕ) : ℝ) :=
    goldG_term_le 43 1 hp (by norm_num) (((10243:ℝ)/4000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((10243:ℝ)/4000))^(3*1) / (((43 ^ (1-1) * (43-1) : ℕ) : ℝ)) ≤ ((103:ℝ)/100) * ((((136811:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((103:ℝ)/100) := by norm_num
  have hlo12 : ((136811:ℝ)/100000) ≤ (43:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((136811:ℝ)/100000)) (by norm_num) (43:ℝ) (by norm_num)
  have hlo : (((136811:ℝ)/100000)) ^ 1 ≤ (43:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (43:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((103:ℝ)/100) * ((((136811:ℝ)/100000)) ^ 1) ≤ ((103:ℝ)/100) * ((43:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_chk_47_1 :
    goldG (47 ^ 1) ≤ ((101:ℝ)/100) * (47:ℝ)^(((1:ℕ):ℝ)/12) := by
  have hp : Nat.Prime 47 := by decide
  rw [goldG_prime_pow 47 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ((47 ^ 0 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (47 ^ 0) : ℕ) : ℝ) = 1 := by
    rw [Nat.pow_zero, Nat.totient_one]
    norm_num
  have h1 : ((47 ^ 1 : ℕ) : ℝ)^((3:ℝ)/4) / ((Nat.totient (47 ^ 1) : ℕ) : ℝ)
      ≤ (((130917:ℝ)/50000))^(3*1) / ((47 ^ (1-1) * (47-1) : ℕ) : ℝ) :=
    goldG_term_le 47 1 hp (by norm_num) (((130917:ℝ)/50000)) (by norm_num) (by norm_num)
  have htot : (0:ℝ) + 1 + (((130917:ℝ)/50000))^(3*1) / (((47 ^ (1-1) * (47-1) : ℕ) : ℝ)) ≤ ((101:ℝ)/100) * ((((137829:ℝ)/100000)) ^ 1) := by norm_num
  have hMpos : 0 ≤ ((101:ℝ)/100) := by norm_num
  have hlo12 : ((137829:ℝ)/100000) ≤ (47:ℝ)^((1:ℝ)/12) :=
    le_rpow_twelfth (((137829:ℝ)/100000)) (by norm_num) (47:ℝ) (by norm_num)
  have hlo : (((137829:ℝ)/100000)) ^ 1 ≤ (47:ℝ)^(((1:ℕ):ℝ)/12) := by
    rw [← rpow_inv_twelve (47:ℝ) (by norm_num) 1]
    exact pow_le_pow_left₀ (by norm_num) hlo12 1
  have hfin : ((101:ℝ)/100) * ((((137829:ℝ)/100000)) ^ 1) ≤ ((101:ℝ)/100) * ((47:ℝ)^(((1:ℕ):ℝ)/12)) :=
    mul_le_mul_of_nonneg_left hlo hMpos
  linarith [htot, hfin]

theorem goldG_table_2 :
    ∀ a : ℕ, 1 ≤ a → goldG (2 ^ a) ≤ ((563:ℝ)/100) * (2:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 2 (by decide) (((563:ℝ)/100)) 7 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_2_1
    · exact goldG_chk_2_2
    · exact goldG_chk_2_3
    · exact goldG_chk_2_4
    · exact goldG_chk_2_5
    · exact goldG_chk_2_6
    · exact goldG_chk_2_7
  · have hp4 : (2:ℝ) ≤ (((118921:ℝ)/100000)) ^ 4 := by norm_num
    have h34 : (2:ℝ)^((3:ℝ)/4) ≤ (((118921:ℝ)/100000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((52973:ℝ)/50000) ≤ (2:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((52973:ℝ)/50000)) (by norm_num) (2:ℝ) (by norm_num)
    have hr12 : 1 ≤ (2:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (2:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((563:ℝ)/100) := by norm_num
    have e2 : (((52973:ℝ)/50000)) ^ 28 ≤ (2:ℝ)^(((7:ℕ):ℝ)/3) := by
      have hexp : (2:ℝ)^(((7:ℕ):ℝ)/3) = (2:ℝ)^(((28:ℕ):ℝ)/12) := by
        rw [show ((7:ℕ):ℝ)/3 = (((28:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (2:ℝ) (by norm_num) 28]
      exact pow_le_pow_left₀ (by norm_num) hlo12 28
    calc (2:ℝ)^((3:ℝ)/4) / ((2:ℝ) - 1)
        ≤ (((118921:ℝ)/100000)) ^ 3 / ((2:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((52973:ℝ)/50000) - 1) * ((563:ℝ)/100) * ((((52973:ℝ)/50000)) ^ 28) := by norm_num
      _ ≤ ((2:ℝ)^((1:ℝ)/12) - 1) * ((563:ℝ)/100) * ((2:ℝ)^(((7:ℕ):ℝ)/3)) := by
          have t1 : (((52973:ℝ)/50000) - 1) * ((563:ℝ)/100) ≤ ((2:ℝ)^((1:ℝ)/12) - 1) * ((563:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((52973:ℝ)/50000) - 1) * ((563:ℝ)/100)) * ((((52973:ℝ)/50000)) ^ 28)
              ≤ (((2:ℝ)^((1:ℝ)/12) - 1) * ((563:ℝ)/100)) * ((((52973:ℝ)/50000)) ^ 28) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((2:ℝ)^((1:ℝ)/12) - 1) * ((563:ℝ)/100)) * ((((52973:ℝ)/50000)) ^ 28)
              ≤ (((2:ℝ)^((1:ℝ)/12) - 1) * ((563:ℝ)/100)) * ((2:ℝ)^(((7:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_3 :
    ∀ a : ℕ, 1 ≤ a → goldG (3 ^ a) ≤ ((289:ℝ)/100) * (3:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 3 (by decide) (((289:ℝ)/100)) 4 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_3_1
    · exact goldG_chk_3_2
    · exact goldG_chk_3_3
    · exact goldG_chk_3_4
  · have hp4 : (3:ℝ) ≤ (((16451:ℝ)/12500)) ^ 4 := by norm_num
    have h34 : (3:ℝ)^((3:ℝ)/4) ≤ (((16451:ℝ)/12500)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((109587:ℝ)/100000) ≤ (3:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((109587:ℝ)/100000)) (by norm_num) (3:ℝ) (by norm_num)
    have hr12 : 1 ≤ (3:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (3:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((289:ℝ)/100) := by norm_num
    have e2 : (((109587:ℝ)/100000)) ^ 16 ≤ (3:ℝ)^(((4:ℕ):ℝ)/3) := by
      have hexp : (3:ℝ)^(((4:ℕ):ℝ)/3) = (3:ℝ)^(((16:ℕ):ℝ)/12) := by
        rw [show ((4:ℕ):ℝ)/3 = (((16:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (3:ℝ) (by norm_num) 16]
      exact pow_le_pow_left₀ (by norm_num) hlo12 16
    calc (3:ℝ)^((3:ℝ)/4) / ((3:ℝ) - 1)
        ≤ (((16451:ℝ)/12500)) ^ 3 / ((3:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((109587:ℝ)/100000) - 1) * ((289:ℝ)/100) * ((((109587:ℝ)/100000)) ^ 16) := by norm_num
      _ ≤ ((3:ℝ)^((1:ℝ)/12) - 1) * ((289:ℝ)/100) * ((3:ℝ)^(((4:ℕ):ℝ)/3)) := by
          have t1 : (((109587:ℝ)/100000) - 1) * ((289:ℝ)/100) ≤ ((3:ℝ)^((1:ℝ)/12) - 1) * ((289:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((109587:ℝ)/100000) - 1) * ((289:ℝ)/100)) * ((((109587:ℝ)/100000)) ^ 16)
              ≤ (((3:ℝ)^((1:ℝ)/12) - 1) * ((289:ℝ)/100)) * ((((109587:ℝ)/100000)) ^ 16) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((3:ℝ)^((1:ℝ)/12) - 1) * ((289:ℝ)/100)) * ((((109587:ℝ)/100000)) ^ 16)
              ≤ (((3:ℝ)^((1:ℝ)/12) - 1) * ((289:ℝ)/100)) * ((3:ℝ)^(((4:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_5 :
    ∀ a : ℕ, 1 ≤ a → goldG (5 ^ a) ≤ ((93:ℝ)/50) * (5:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 5 (by decide) (((93:ℝ)/50)) 3 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_5_1
    · exact goldG_chk_5_2
    · exact goldG_chk_5_3
  · have hp4 : (5:ℝ) ≤ (((29907:ℝ)/20000)) ^ 4 := by norm_num
    have h34 : (5:ℝ)^((3:ℝ)/4) ≤ (((29907:ℝ)/20000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((7147:ℝ)/6250) ≤ (5:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((7147:ℝ)/6250)) (by norm_num) (5:ℝ) (by norm_num)
    have hr12 : 1 ≤ (5:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (5:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((93:ℝ)/50) := by norm_num
    have e2 : (((7147:ℝ)/6250)) ^ 12 ≤ (5:ℝ)^(((3:ℕ):ℝ)/3) := by
      have hexp : (5:ℝ)^(((3:ℕ):ℝ)/3) = (5:ℝ)^(((12:ℕ):ℝ)/12) := by
        rw [show ((3:ℕ):ℝ)/3 = (((12:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (5:ℝ) (by norm_num) 12]
      exact pow_le_pow_left₀ (by norm_num) hlo12 12
    calc (5:ℝ)^((3:ℝ)/4) / ((5:ℝ) - 1)
        ≤ (((29907:ℝ)/20000)) ^ 3 / ((5:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((7147:ℝ)/6250) - 1) * ((93:ℝ)/50) * ((((7147:ℝ)/6250)) ^ 12) := by norm_num
      _ ≤ ((5:ℝ)^((1:ℝ)/12) - 1) * ((93:ℝ)/50) * ((5:ℝ)^(((3:ℕ):ℝ)/3)) := by
          have t1 : (((7147:ℝ)/6250) - 1) * ((93:ℝ)/50) ≤ ((5:ℝ)^((1:ℝ)/12) - 1) * ((93:ℝ)/50) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((7147:ℝ)/6250) - 1) * ((93:ℝ)/50)) * ((((7147:ℝ)/6250)) ^ 12)
              ≤ (((5:ℝ)^((1:ℝ)/12) - 1) * ((93:ℝ)/50)) * ((((7147:ℝ)/6250)) ^ 12) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((5:ℝ)^((1:ℝ)/12) - 1) * ((93:ℝ)/50)) * ((((7147:ℝ)/6250)) ^ 12)
              ≤ (((5:ℝ)^((1:ℝ)/12) - 1) * ((93:ℝ)/50)) * ((5:ℝ)^(((3:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_7 :
    ∀ a : ℕ, 1 ≤ a → goldG (7 ^ a) ≤ ((157:ℝ)/100) * (7:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 7 (by decide) (((157:ℝ)/100)) 2 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_7_1
    · exact goldG_chk_7_2
  · have hp4 : (7:ℝ) ≤ (((81329:ℝ)/50000)) ^ 4 := by norm_num
    have h34 : (7:ℝ)^((3:ℝ)/4) ≤ (((81329:ℝ)/50000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((29401:ℝ)/25000) ≤ (7:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((29401:ℝ)/25000)) (by norm_num) (7:ℝ) (by norm_num)
    have hr12 : 1 ≤ (7:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (7:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((157:ℝ)/100) := by norm_num
    have e2 : (((29401:ℝ)/25000)) ^ 8 ≤ (7:ℝ)^(((2:ℕ):ℝ)/3) := by
      have hexp : (7:ℝ)^(((2:ℕ):ℝ)/3) = (7:ℝ)^(((8:ℕ):ℝ)/12) := by
        rw [show ((2:ℕ):ℝ)/3 = (((8:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (7:ℝ) (by norm_num) 8]
      exact pow_le_pow_left₀ (by norm_num) hlo12 8
    calc (7:ℝ)^((3:ℝ)/4) / ((7:ℝ) - 1)
        ≤ (((81329:ℝ)/50000)) ^ 3 / ((7:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((29401:ℝ)/25000) - 1) * ((157:ℝ)/100) * ((((29401:ℝ)/25000)) ^ 8) := by norm_num
      _ ≤ ((7:ℝ)^((1:ℝ)/12) - 1) * ((157:ℝ)/100) * ((7:ℝ)^(((2:ℕ):ℝ)/3)) := by
          have t1 : (((29401:ℝ)/25000) - 1) * ((157:ℝ)/100) ≤ ((7:ℝ)^((1:ℝ)/12) - 1) * ((157:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((29401:ℝ)/25000) - 1) * ((157:ℝ)/100)) * ((((29401:ℝ)/25000)) ^ 8)
              ≤ (((7:ℝ)^((1:ℝ)/12) - 1) * ((157:ℝ)/100)) * ((((29401:ℝ)/25000)) ^ 8) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((7:ℝ)^((1:ℝ)/12) - 1) * ((157:ℝ)/100)) * ((((29401:ℝ)/25000)) ^ 8)
              ≤ (((7:ℝ)^((1:ℝ)/12) - 1) * ((157:ℝ)/100)) * ((7:ℝ)^(((2:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_11 :
    ∀ a : ℕ, 1 ≤ a → goldG (11 ^ a) ≤ ((33:ℝ)/25) * (11:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 11 (by decide) (((33:ℝ)/25)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_11_1
  · have hp4 : (11:ℝ) ≤ (((182117:ℝ)/100000)) ^ 4 := by norm_num
    have h34 : (11:ℝ)^((3:ℝ)/4) ≤ (((182117:ℝ)/100000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((61059:ℝ)/50000) ≤ (11:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((61059:ℝ)/50000)) (by norm_num) (11:ℝ) (by norm_num)
    have hr12 : 1 ≤ (11:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (11:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((33:ℝ)/25) := by norm_num
    have e2 : (((61059:ℝ)/50000)) ^ 4 ≤ (11:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (11:ℝ)^(((1:ℕ):ℝ)/3) = (11:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (11:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (11:ℝ)^((3:ℝ)/4) / ((11:ℝ) - 1)
        ≤ (((182117:ℝ)/100000)) ^ 3 / ((11:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((61059:ℝ)/50000) - 1) * ((33:ℝ)/25) * ((((61059:ℝ)/50000)) ^ 4) := by norm_num
      _ ≤ ((11:ℝ)^((1:ℝ)/12) - 1) * ((33:ℝ)/25) * ((11:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((61059:ℝ)/50000) - 1) * ((33:ℝ)/25) ≤ ((11:ℝ)^((1:ℝ)/12) - 1) * ((33:ℝ)/25) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((61059:ℝ)/50000) - 1) * ((33:ℝ)/25)) * ((((61059:ℝ)/50000)) ^ 4)
              ≤ (((11:ℝ)^((1:ℝ)/12) - 1) * ((33:ℝ)/25)) * ((((61059:ℝ)/50000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((11:ℝ)^((1:ℝ)/12) - 1) * ((33:ℝ)/25)) * ((((61059:ℝ)/50000)) ^ 4)
              ≤ (((11:ℝ)^((1:ℝ)/12) - 1) * ((33:ℝ)/25)) * ((11:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_13 :
    ∀ a : ℕ, 1 ≤ a → goldG (13 ^ a) ≤ ((127:ℝ)/100) * (13:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 13 (by decide) (((127:ℝ)/100)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_13_1
  · have hp4 : (13:ℝ) ≤ (((189883:ℝ)/100000)) ^ 4 := by norm_num
    have h34 : (13:ℝ)^((3:ℝ)/4) ≤ (((189883:ℝ)/100000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((12383:ℝ)/10000) ≤ (13:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((12383:ℝ)/10000)) (by norm_num) (13:ℝ) (by norm_num)
    have hr12 : 1 ≤ (13:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (13:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((127:ℝ)/100) := by norm_num
    have e2 : (((12383:ℝ)/10000)) ^ 4 ≤ (13:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (13:ℝ)^(((1:ℕ):ℝ)/3) = (13:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (13:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (13:ℝ)^((3:ℝ)/4) / ((13:ℝ) - 1)
        ≤ (((189883:ℝ)/100000)) ^ 3 / ((13:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((12383:ℝ)/10000) - 1) * ((127:ℝ)/100) * ((((12383:ℝ)/10000)) ^ 4) := by norm_num
      _ ≤ ((13:ℝ)^((1:ℝ)/12) - 1) * ((127:ℝ)/100) * ((13:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((12383:ℝ)/10000) - 1) * ((127:ℝ)/100) ≤ ((13:ℝ)^((1:ℝ)/12) - 1) * ((127:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((12383:ℝ)/10000) - 1) * ((127:ℝ)/100)) * ((((12383:ℝ)/10000)) ^ 4)
              ≤ (((13:ℝ)^((1:ℝ)/12) - 1) * ((127:ℝ)/100)) * ((((12383:ℝ)/10000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((13:ℝ)^((1:ℝ)/12) - 1) * ((127:ℝ)/100)) * ((((12383:ℝ)/10000)) ^ 4)
              ≤ (((13:ℝ)^((1:ℝ)/12) - 1) * ((127:ℝ)/100)) * ((13:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_17 :
    ∀ a : ℕ, 1 ≤ a → goldG (17 ^ a) ≤ ((121:ℝ)/100) * (17:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 17 (by decide) (((121:ℝ)/100)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_17_1
  · have hp4 : (17:ℝ) ≤ (((40611:ℝ)/20000)) ^ 4 := by norm_num
    have h34 : (17:ℝ)^((3:ℝ)/4) ≤ (((40611:ℝ)/20000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((12663:ℝ)/10000) ≤ (17:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((12663:ℝ)/10000)) (by norm_num) (17:ℝ) (by norm_num)
    have hr12 : 1 ≤ (17:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (17:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((121:ℝ)/100) := by norm_num
    have e2 : (((12663:ℝ)/10000)) ^ 4 ≤ (17:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (17:ℝ)^(((1:ℕ):ℝ)/3) = (17:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (17:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (17:ℝ)^((3:ℝ)/4) / ((17:ℝ) - 1)
        ≤ (((40611:ℝ)/20000)) ^ 3 / ((17:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((12663:ℝ)/10000) - 1) * ((121:ℝ)/100) * ((((12663:ℝ)/10000)) ^ 4) := by norm_num
      _ ≤ ((17:ℝ)^((1:ℝ)/12) - 1) * ((121:ℝ)/100) * ((17:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((12663:ℝ)/10000) - 1) * ((121:ℝ)/100) ≤ ((17:ℝ)^((1:ℝ)/12) - 1) * ((121:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((12663:ℝ)/10000) - 1) * ((121:ℝ)/100)) * ((((12663:ℝ)/10000)) ^ 4)
              ≤ (((17:ℝ)^((1:ℝ)/12) - 1) * ((121:ℝ)/100)) * ((((12663:ℝ)/10000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((17:ℝ)^((1:ℝ)/12) - 1) * ((121:ℝ)/100)) * ((((12663:ℝ)/10000)) ^ 4)
              ≤ (((17:ℝ)^((1:ℝ)/12) - 1) * ((121:ℝ)/100)) * ((17:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_19 :
    ∀ a : ℕ, 1 ≤ a → goldG (19 ^ a) ≤ ((59:ℝ)/50) * (19:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 19 (by decide) (((59:ℝ)/50)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_19_1
  · have hp4 : (19:ℝ) ≤ (((10439:ℝ)/5000)) ^ 4 := by norm_num
    have h34 : (19:ℝ)^((3:ℝ)/4) ≤ (((10439:ℝ)/5000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((127809:ℝ)/100000) ≤ (19:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((127809:ℝ)/100000)) (by norm_num) (19:ℝ) (by norm_num)
    have hr12 : 1 ≤ (19:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (19:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((59:ℝ)/50) := by norm_num
    have e2 : (((127809:ℝ)/100000)) ^ 4 ≤ (19:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (19:ℝ)^(((1:ℕ):ℝ)/3) = (19:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (19:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (19:ℝ)^((3:ℝ)/4) / ((19:ℝ) - 1)
        ≤ (((10439:ℝ)/5000)) ^ 3 / ((19:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((127809:ℝ)/100000) - 1) * ((59:ℝ)/50) * ((((127809:ℝ)/100000)) ^ 4) := by norm_num
      _ ≤ ((19:ℝ)^((1:ℝ)/12) - 1) * ((59:ℝ)/50) * ((19:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((127809:ℝ)/100000) - 1) * ((59:ℝ)/50) ≤ ((19:ℝ)^((1:ℝ)/12) - 1) * ((59:ℝ)/50) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((127809:ℝ)/100000) - 1) * ((59:ℝ)/50)) * ((((127809:ℝ)/100000)) ^ 4)
              ≤ (((19:ℝ)^((1:ℝ)/12) - 1) * ((59:ℝ)/50)) * ((((127809:ℝ)/100000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((19:ℝ)^((1:ℝ)/12) - 1) * ((59:ℝ)/50)) * ((((127809:ℝ)/100000)) ^ 4)
              ≤ (((19:ℝ)^((1:ℝ)/12) - 1) * ((59:ℝ)/50)) * ((19:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_23 :
    ∀ a : ℕ, 1 ≤ a → goldG (23 ^ a) ≤ ((57:ℝ)/50) * (23:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 23 (by decide) (((57:ℝ)/50)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_23_1
  · have hp4 : (23:ℝ) ≤ (((109497:ℝ)/50000)) ^ 4 := by norm_num
    have h34 : (23:ℝ)^((3:ℝ)/4) ≤ (((109497:ℝ)/50000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((6493:ℝ)/5000) ≤ (23:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((6493:ℝ)/5000)) (by norm_num) (23:ℝ) (by norm_num)
    have hr12 : 1 ≤ (23:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (23:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((57:ℝ)/50) := by norm_num
    have e2 : (((6493:ℝ)/5000)) ^ 4 ≤ (23:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (23:ℝ)^(((1:ℕ):ℝ)/3) = (23:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (23:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (23:ℝ)^((3:ℝ)/4) / ((23:ℝ) - 1)
        ≤ (((109497:ℝ)/50000)) ^ 3 / ((23:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((6493:ℝ)/5000) - 1) * ((57:ℝ)/50) * ((((6493:ℝ)/5000)) ^ 4) := by norm_num
      _ ≤ ((23:ℝ)^((1:ℝ)/12) - 1) * ((57:ℝ)/50) * ((23:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((6493:ℝ)/5000) - 1) * ((57:ℝ)/50) ≤ ((23:ℝ)^((1:ℝ)/12) - 1) * ((57:ℝ)/50) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((6493:ℝ)/5000) - 1) * ((57:ℝ)/50)) * ((((6493:ℝ)/5000)) ^ 4)
              ≤ (((23:ℝ)^((1:ℝ)/12) - 1) * ((57:ℝ)/50)) * ((((6493:ℝ)/5000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((23:ℝ)^((1:ℝ)/12) - 1) * ((57:ℝ)/50)) * ((((6493:ℝ)/5000)) ^ 4)
              ≤ (((23:ℝ)^((1:ℝ)/12) - 1) * ((57:ℝ)/50)) * ((23:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_29 :
    ∀ a : ℕ, 1 ≤ a → goldG (29 ^ a) ≤ ((11:ℝ)/10) * (29:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 29 (by decide) (((11:ℝ)/10)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_29_1
  · have hp4 : (29:ℝ) ≤ (((11603:ℝ)/5000)) ^ 4 := by norm_num
    have h34 : (29:ℝ)^((3:ℝ)/4) ≤ (((11603:ℝ)/5000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((132393:ℝ)/100000) ≤ (29:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((132393:ℝ)/100000)) (by norm_num) (29:ℝ) (by norm_num)
    have hr12 : 1 ≤ (29:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (29:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((11:ℝ)/10) := by norm_num
    have e2 : (((132393:ℝ)/100000)) ^ 4 ≤ (29:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (29:ℝ)^(((1:ℕ):ℝ)/3) = (29:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (29:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (29:ℝ)^((3:ℝ)/4) / ((29:ℝ) - 1)
        ≤ (((11603:ℝ)/5000)) ^ 3 / ((29:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((132393:ℝ)/100000) - 1) * ((11:ℝ)/10) * ((((132393:ℝ)/100000)) ^ 4) := by norm_num
      _ ≤ ((29:ℝ)^((1:ℝ)/12) - 1) * ((11:ℝ)/10) * ((29:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((132393:ℝ)/100000) - 1) * ((11:ℝ)/10) ≤ ((29:ℝ)^((1:ℝ)/12) - 1) * ((11:ℝ)/10) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((132393:ℝ)/100000) - 1) * ((11:ℝ)/10)) * ((((132393:ℝ)/100000)) ^ 4)
              ≤ (((29:ℝ)^((1:ℝ)/12) - 1) * ((11:ℝ)/10)) * ((((132393:ℝ)/100000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((29:ℝ)^((1:ℝ)/12) - 1) * ((11:ℝ)/10)) * ((((132393:ℝ)/100000)) ^ 4)
              ≤ (((29:ℝ)^((1:ℝ)/12) - 1) * ((11:ℝ)/10)) * ((29:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_31 :
    ∀ a : ℕ, 1 ≤ a → goldG (31 ^ a) ≤ ((109:ℝ)/100) * (31:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 31 (by decide) (((109:ℝ)/100)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_31_1
  · have hp4 : (31:ℝ) ≤ (((117981:ℝ)/50000)) ^ 4 := by norm_num
    have h34 : (31:ℝ)^((3:ℝ)/4) ≤ (((117981:ℝ)/50000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((133131:ℝ)/100000) ≤ (31:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((133131:ℝ)/100000)) (by norm_num) (31:ℝ) (by norm_num)
    have hr12 : 1 ≤ (31:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (31:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((109:ℝ)/100) := by norm_num
    have e2 : (((133131:ℝ)/100000)) ^ 4 ≤ (31:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (31:ℝ)^(((1:ℕ):ℝ)/3) = (31:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (31:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (31:ℝ)^((3:ℝ)/4) / ((31:ℝ) - 1)
        ≤ (((117981:ℝ)/50000)) ^ 3 / ((31:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((133131:ℝ)/100000) - 1) * ((109:ℝ)/100) * ((((133131:ℝ)/100000)) ^ 4) := by norm_num
      _ ≤ ((31:ℝ)^((1:ℝ)/12) - 1) * ((109:ℝ)/100) * ((31:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((133131:ℝ)/100000) - 1) * ((109:ℝ)/100) ≤ ((31:ℝ)^((1:ℝ)/12) - 1) * ((109:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((133131:ℝ)/100000) - 1) * ((109:ℝ)/100)) * ((((133131:ℝ)/100000)) ^ 4)
              ≤ (((31:ℝ)^((1:ℝ)/12) - 1) * ((109:ℝ)/100)) * ((((133131:ℝ)/100000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((31:ℝ)^((1:ℝ)/12) - 1) * ((109:ℝ)/100)) * ((((133131:ℝ)/100000)) ^ 4)
              ≤ (((31:ℝ)^((1:ℝ)/12) - 1) * ((109:ℝ)/100)) * ((31:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_37 :
    ∀ a : ℕ, 1 ≤ a → goldG (37 ^ a) ≤ ((21:ℝ)/20) * (37:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 37 (by decide) (((21:ℝ)/20)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_37_1
  · have hp4 : (37:ℝ) ≤ (((246633:ℝ)/100000)) ^ 4 := by norm_num
    have h34 : (37:ℝ)^((3:ℝ)/4) ≤ (((246633:ℝ)/100000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((33777:ℝ)/25000) ≤ (37:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((33777:ℝ)/25000)) (by norm_num) (37:ℝ) (by norm_num)
    have hr12 : 1 ≤ (37:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (37:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((21:ℝ)/20) := by norm_num
    have e2 : (((33777:ℝ)/25000)) ^ 4 ≤ (37:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (37:ℝ)^(((1:ℕ):ℝ)/3) = (37:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (37:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (37:ℝ)^((3:ℝ)/4) / ((37:ℝ) - 1)
        ≤ (((246633:ℝ)/100000)) ^ 3 / ((37:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((33777:ℝ)/25000) - 1) * ((21:ℝ)/20) * ((((33777:ℝ)/25000)) ^ 4) := by norm_num
      _ ≤ ((37:ℝ)^((1:ℝ)/12) - 1) * ((21:ℝ)/20) * ((37:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((33777:ℝ)/25000) - 1) * ((21:ℝ)/20) ≤ ((37:ℝ)^((1:ℝ)/12) - 1) * ((21:ℝ)/20) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((33777:ℝ)/25000) - 1) * ((21:ℝ)/20)) * ((((33777:ℝ)/25000)) ^ 4)
              ≤ (((37:ℝ)^((1:ℝ)/12) - 1) * ((21:ℝ)/20)) * ((((33777:ℝ)/25000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((37:ℝ)^((1:ℝ)/12) - 1) * ((21:ℝ)/20)) * ((((33777:ℝ)/25000)) ^ 4)
              ≤ (((37:ℝ)^((1:ℝ)/12) - 1) * ((21:ℝ)/20)) * ((37:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_41 :
    ∀ a : ℕ, 1 ≤ a → goldG (41 ^ a) ≤ ((26:ℝ)/25) * (41:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 41 (by decide) (((26:ℝ)/25)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_41_1
  · have hp4 : (41:ℝ) ≤ (((63261:ℝ)/25000)) ^ 4 := by norm_num
    have h34 : (41:ℝ)^((3:ℝ)/4) ≤ (((63261:ℝ)/25000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((136269:ℝ)/100000) ≤ (41:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((136269:ℝ)/100000)) (by norm_num) (41:ℝ) (by norm_num)
    have hr12 : 1 ≤ (41:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (41:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((26:ℝ)/25) := by norm_num
    have e2 : (((136269:ℝ)/100000)) ^ 4 ≤ (41:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (41:ℝ)^(((1:ℕ):ℝ)/3) = (41:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (41:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (41:ℝ)^((3:ℝ)/4) / ((41:ℝ) - 1)
        ≤ (((63261:ℝ)/25000)) ^ 3 / ((41:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((136269:ℝ)/100000) - 1) * ((26:ℝ)/25) * ((((136269:ℝ)/100000)) ^ 4) := by norm_num
      _ ≤ ((41:ℝ)^((1:ℝ)/12) - 1) * ((26:ℝ)/25) * ((41:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((136269:ℝ)/100000) - 1) * ((26:ℝ)/25) ≤ ((41:ℝ)^((1:ℝ)/12) - 1) * ((26:ℝ)/25) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((136269:ℝ)/100000) - 1) * ((26:ℝ)/25)) * ((((136269:ℝ)/100000)) ^ 4)
              ≤ (((41:ℝ)^((1:ℝ)/12) - 1) * ((26:ℝ)/25)) * ((((136269:ℝ)/100000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((41:ℝ)^((1:ℝ)/12) - 1) * ((26:ℝ)/25)) * ((((136269:ℝ)/100000)) ^ 4)
              ≤ (((41:ℝ)^((1:ℝ)/12) - 1) * ((26:ℝ)/25)) * ((41:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_43 :
    ∀ a : ℕ, 1 ≤ a → goldG (43 ^ a) ≤ ((103:ℝ)/100) * (43:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 43 (by decide) (((103:ℝ)/100)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_43_1
  · have hp4 : (43:ℝ) ≤ (((10243:ℝ)/4000)) ^ 4 := by norm_num
    have h34 : (43:ℝ)^((3:ℝ)/4) ≤ (((10243:ℝ)/4000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((136811:ℝ)/100000) ≤ (43:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((136811:ℝ)/100000)) (by norm_num) (43:ℝ) (by norm_num)
    have hr12 : 1 ≤ (43:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (43:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((103:ℝ)/100) := by norm_num
    have e2 : (((136811:ℝ)/100000)) ^ 4 ≤ (43:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (43:ℝ)^(((1:ℕ):ℝ)/3) = (43:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (43:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (43:ℝ)^((3:ℝ)/4) / ((43:ℝ) - 1)
        ≤ (((10243:ℝ)/4000)) ^ 3 / ((43:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((136811:ℝ)/100000) - 1) * ((103:ℝ)/100) * ((((136811:ℝ)/100000)) ^ 4) := by norm_num
      _ ≤ ((43:ℝ)^((1:ℝ)/12) - 1) * ((103:ℝ)/100) * ((43:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((136811:ℝ)/100000) - 1) * ((103:ℝ)/100) ≤ ((43:ℝ)^((1:ℝ)/12) - 1) * ((103:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((136811:ℝ)/100000) - 1) * ((103:ℝ)/100)) * ((((136811:ℝ)/100000)) ^ 4)
              ≤ (((43:ℝ)^((1:ℝ)/12) - 1) * ((103:ℝ)/100)) * ((((136811:ℝ)/100000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((43:ℝ)^((1:ℝ)/12) - 1) * ((103:ℝ)/100)) * ((((136811:ℝ)/100000)) ^ 4)
              ≤ (((43:ℝ)^((1:ℝ)/12) - 1) * ((103:ℝ)/100)) * ((43:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

theorem goldG_table_47 :
    ∀ a : ℕ, 1 ≤ a → goldG (47 ^ a) ≤ ((101:ℝ)/100) * (47:ℝ)^((a:ℝ)/12) := by
  apply goldG_prime_pow_le 47 (by decide) (((101:ℝ)/100)) 1 (by norm_num) (by norm_num)
  · intro b hb1 hb0
    interval_cases b
    · exact goldG_chk_47_1
  · have hp4 : (47:ℝ) ≤ (((130917:ℝ)/50000)) ^ 4 := by norm_num
    have h34 : (47:ℝ)^((3:ℝ)/4) ≤ (((130917:ℝ)/50000)) ^ 3 :=
      rpow_fourth_mul_le (by norm_num) (by norm_num) hp4 3
    have hlo12 : ((137829:ℝ)/100000) ≤ (47:ℝ)^((1:ℝ)/12) :=
      le_rpow_twelfth (((137829:ℝ)/100000)) (by norm_num) (47:ℝ) (by norm_num)
    have hr12 : 1 ≤ (47:ℝ)^((1:ℝ)/12) := by
      have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
        (by norm_num : (1:ℝ) ≤ (47:ℝ)) (by norm_num : 0 ≤ (1:ℝ)/12)
      rwa [Real.one_rpow] at h
    have hMpos : 0 ≤ ((101:ℝ)/100) := by norm_num
    have e2 : (((137829:ℝ)/100000)) ^ 4 ≤ (47:ℝ)^(((1:ℕ):ℝ)/3) := by
      have hexp : (47:ℝ)^(((1:ℕ):ℝ)/3) = (47:ℝ)^(((4:ℕ):ℝ)/12) := by
        rw [show ((1:ℕ):ℝ)/3 = (((4:ℕ):ℝ)/12) by push_cast; ring]
      rw [hexp, ← rpow_inv_twelve (47:ℝ) (by norm_num) 4]
      exact pow_le_pow_left₀ (by norm_num) hlo12 4
    calc (47:ℝ)^((3:ℝ)/4) / ((47:ℝ) - 1)
        ≤ (((130917:ℝ)/50000)) ^ 3 / ((47:ℝ) - 1) := div_le_div_of_nonneg_right h34 (by norm_num)
      _ ≤ (((137829:ℝ)/100000) - 1) * ((101:ℝ)/100) * ((((137829:ℝ)/100000)) ^ 4) := by norm_num
      _ ≤ ((47:ℝ)^((1:ℝ)/12) - 1) * ((101:ℝ)/100) * ((47:ℝ)^(((1:ℕ):ℝ)/3)) := by
          have t1 : (((137829:ℝ)/100000) - 1) * ((101:ℝ)/100) ≤ ((47:ℝ)^((1:ℝ)/12) - 1) * ((101:ℝ)/100) :=
            mul_le_mul_of_nonneg_right (by linarith [hlo12]) hMpos
          have t2 : ((((137829:ℝ)/100000) - 1) * ((101:ℝ)/100)) * ((((137829:ℝ)/100000)) ^ 4)
              ≤ (((47:ℝ)^((1:ℝ)/12) - 1) * ((101:ℝ)/100)) * ((((137829:ℝ)/100000)) ^ 4) :=
            mul_le_mul_of_nonneg_right t1 (by positivity)
          have t3 : (((47:ℝ)^((1:ℝ)/12) - 1) * ((101:ℝ)/100)) * ((((137829:ℝ)/100000)) ^ 4)
              ≤ (((47:ℝ)^((1:ℝ)/12) - 1) * ((101:ℝ)/100)) * ((47:ℝ)^(((1:ℕ):ℝ)/3)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith [hr12]) hMpos)
          exact le_trans t2 t3

/-! ### The constant table and the global goldG bound -/
noncomputable def cBound (q : ℕ) : ℝ :=
  if q = 2 then ((563:ℝ)/100)
  else if q = 3 then ((289:ℝ)/100)
  else if q = 5 then ((93:ℝ)/50)
  else if q = 7 then ((157:ℝ)/100)
  else if q = 11 then ((33:ℝ)/25)
  else if q = 13 then ((127:ℝ)/100)
  else if q = 17 then ((121:ℝ)/100)
  else if q = 19 then ((59:ℝ)/50)
  else if q = 23 then ((57:ℝ)/50)
  else if q = 29 then ((11:ℝ)/10)
  else if q = 31 then ((109:ℝ)/100)
  else if q = 37 then ((21:ℝ)/20)
  else if q = 41 then ((26:ℝ)/25)
  else if q = 43 then ((103:ℝ)/100)
  else if q = 47 then ((101:ℝ)/100)
  else 1

def primes47 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

theorem cBound_nonneg (q : ℕ) : 0 ≤ cBound q := by
  by_cases h2 : q = 2
  · rw [h2, show cBound 2 = ((563:ℝ)/100) from rfl]; norm_num
  by_cases h3 : q = 3
  · rw [h3, show cBound 3 = ((289:ℝ)/100) from rfl]; norm_num
  by_cases h5 : q = 5
  · rw [h5, show cBound 5 = ((93:ℝ)/50) from rfl]; norm_num
  by_cases h7 : q = 7
  · rw [h7, show cBound 7 = ((157:ℝ)/100) from rfl]; norm_num
  by_cases h11 : q = 11
  · rw [h11, show cBound 11 = ((33:ℝ)/25) from rfl]; norm_num
  by_cases h13 : q = 13
  · rw [h13, show cBound 13 = ((127:ℝ)/100) from rfl]; norm_num
  by_cases h17 : q = 17
  · rw [h17, show cBound 17 = ((121:ℝ)/100) from rfl]; norm_num
  by_cases h19 : q = 19
  · rw [h19, show cBound 19 = ((59:ℝ)/50) from rfl]; norm_num
  by_cases h23 : q = 23
  · rw [h23, show cBound 23 = ((57:ℝ)/50) from rfl]; norm_num
  by_cases h29 : q = 29
  · rw [h29, show cBound 29 = ((11:ℝ)/10) from rfl]; norm_num
  by_cases h31 : q = 31
  · rw [h31, show cBound 31 = ((109:ℝ)/100) from rfl]; norm_num
  by_cases h37 : q = 37
  · rw [h37, show cBound 37 = ((21:ℝ)/20) from rfl]; norm_num
  by_cases h41 : q = 41
  · rw [h41, show cBound 41 = ((26:ℝ)/25) from rfl]; norm_num
  by_cases h43 : q = 43
  · rw [h43, show cBound 43 = ((103:ℝ)/100) from rfl]; norm_num
  by_cases h47 : q = 47
  · rw [h47, show cBound 47 = ((101:ℝ)/100) from rfl]; norm_num
  · rw [cBound, if_neg h2, if_neg h3, if_neg h5, if_neg h7, if_neg h11, if_neg h13, if_neg h17, if_neg h19, if_neg h23, if_neg h29, if_neg h31, if_neg h37, if_neg h41, if_neg h43, if_neg h47]
    norm_num

theorem mem_primes47_le (q : ℕ) (hq : q ∈ primes47) : q ≤ 47 := by
  simp [primes47, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

theorem cBound_ge_one_of_mem (q : ℕ) (hq : q ∈ primes47) : 1 ≤ cBound q := by
  simp [primes47, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, show cBound 2 = ((563:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 3 = ((289:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 5 = ((93:ℝ)/50) from rfl]; norm_num
  · rw [h, show cBound 7 = ((157:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 11 = ((33:ℝ)/25) from rfl]; norm_num
  · rw [h, show cBound 13 = ((127:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 17 = ((121:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 19 = ((59:ℝ)/50) from rfl]; norm_num
  · rw [h, show cBound 23 = ((57:ℝ)/50) from rfl]; norm_num
  · rw [h, show cBound 29 = ((11:ℝ)/10) from rfl]; norm_num
  · rw [h, show cBound 31 = ((109:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 37 = ((21:ℝ)/20) from rfl]; norm_num
  · rw [h, show cBound 41 = ((26:ℝ)/25) from rfl]; norm_num
  · rw [h, show cBound 43 = ((103:ℝ)/100) from rfl]; norm_num
  · rw [h, show cBound 47 = ((101:ℝ)/100) from rfl]; norm_num

theorem prime_ge_53 (q : ℕ) (hq : Nat.Prime q) (hnot : q ∉ primes47) : 53 ≤ q := by
  rcases Nat.lt_or_ge q 53 with hlt | hge
  · have hmem : q ∈ primes47 := by
      have h2le : 2 ≤ q := hq.two_le
      interval_cases q <;> first | decide | exact absurd hq (by decide)
    exact absurd hmem hnot
  · exact hge

theorem cBound_eq_one (q : ℕ) (hq : Nat.Prime q) (hnot : q ∉ primes47) : cBound q = 1 := by
  have n2 : q ≠ 2 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n3 : q ≠ 3 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n5 : q ≠ 5 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n7 : q ≠ 7 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n11 : q ≠ 11 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n13 : q ≠ 13 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n17 : q ≠ 17 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n19 : q ≠ 19 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n23 : q ≠ 23 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n29 : q ≠ 29 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n31 : q ≠ 31 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n37 : q ≠ 37 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n41 : q ≠ 41 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n43 : q ≠ 43 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  have n47 : q ≠ 47 := fun hc => hnot (by rw [hc]; simp [primes47, Finset.mem_insert, Finset.mem_singleton])
  rw [cBound, if_neg n2, if_neg n3, if_neg n5, if_neg n7, if_neg n11, if_neg n13, if_neg n17, if_neg n19, if_neg n23, if_neg n29, if_neg n31, if_neg n37, if_neg n41, if_neg n43, if_neg n47]

theorem goldG_bound_prime (q : ℕ) (hq : Nat.Prime q) :
    ∀ a : ℕ, 1 ≤ a → goldG (q ^ a) ≤ cBound q * (q:ℝ)^((a:ℝ)/12) := by
  by_cases h2 : q = 2
  · subst h2; exact goldG_table_2
  by_cases h3 : q = 3
  · subst h3; exact goldG_table_3
  by_cases h5 : q = 5
  · subst h5; exact goldG_table_5
  by_cases h7 : q = 7
  · subst h7; exact goldG_table_7
  by_cases h11 : q = 11
  · subst h11; exact goldG_table_11
  by_cases h13 : q = 13
  · subst h13; exact goldG_table_13
  by_cases h17 : q = 17
  · subst h17; exact goldG_table_17
  by_cases h19 : q = 19
  · subst h19; exact goldG_table_19
  by_cases h23 : q = 23
  · subst h23; exact goldG_table_23
  by_cases h29 : q = 29
  · subst h29; exact goldG_table_29
  by_cases h31 : q = 31
  · subst h31; exact goldG_table_31
  by_cases h37 : q = 37
  · subst h37; exact goldG_table_37
  by_cases h41 : q = 41
  · subst h41; exact goldG_table_41
  by_cases h43 : q = 43
  · subst h43; exact goldG_table_43
  by_cases h47 : q = 47
  · subst h47; exact goldG_table_47
  · have hnot : q ∉ primes47 := by
      intro hc
      simp [primes47, Finset.mem_insert, Finset.mem_singleton, h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47] at hc
    intro a ha
    rw [cBound_eq_one q hq hnot, one_mul]
    exact goldG_tail q hq (prime_ge_53 q hq hnot) a ha

theorem prod_cBound_le (n : ℕ) :
    (∏ q ∈ Nat.primeFactors n, cBound q) ≤ (∏ q ∈ primes47, cBound q) := by
  have hunion : Nat.primeFactors n
      = (Nat.primeFactors n \ primes47) ∪ (Nat.primeFactors n ∩ primes47) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj : Disjoint (Nat.primeFactors n \ primes47) (Nat.primeFactors n ∩ primes47) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext q
    simp
  rw [hunion, Finset.prod_union hdisj]
  have h1 : (∏ q ∈ Nat.primeFactors n \ primes47, cBound q) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    have hq' := Finset.mem_sdiff.mp hq
    exact cBound_eq_one q (Nat.mem_primeFactors.mp hq'.1).1 hq'.2
  rw [h1, one_mul]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
    (fun i _ => cBound_nonneg i) (fun i hi _ => cBound_ge_one_of_mem i hi)

theorem primes47_prod_le : (∏ q ∈ primes47, cBound q) ≤ (2039:ℝ)/10 := by
  show ((563:ℝ)/100) * (((289:ℝ)/100) * (((93:ℝ)/50) * (((157:ℝ)/100) * (((33:ℝ)/25) * (((127:ℝ)/100) * (((121:ℝ)/100) * (((59:ℝ)/50) * (((57:ℝ)/50) * (((11:ℝ)/10) * (((109:ℝ)/100) * (((21:ℝ)/20) * (((26:ℝ)/25) * (((103:ℝ)/100) * (((101:ℝ)/100) * (1))))))))))))))) ≤ (2039:ℝ)/10
  norm_num

theorem goldG_bound (n : ℕ) (hn : 1 ≤ n) : goldG n ≤ (2039:ℝ)/10 * (n:ℝ)^((1:ℝ)/12) := by
  have key := goldG_le_prod cBound cBound_nonneg goldG_bound_prime n hn
  refine le_trans key ?_
  refine mul_le_mul_of_nonneg_right (le_trans (prod_cBound_le n) primes47_prod_le) ?_
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-! ## 模型和的分层上界 -/

section ModelLayering

/-- 点态放缩：质量衰减（H1）与系数 φ 界（H2）合成低窗除子权。 -/
theorem key_frac (mass : ℕ → ℝ) (coef : ℕ → ℝ) (qq : ℕ)
    (g m φg φm φq q c1 : ℝ)
    (hg : 0 < g) (hm : 0 < m) (hφg : 0 < φg) (hφm : 0 < φm) (hφq : 0 < φq)
    (hle : φg * φm ≤ φq) (hc1 : 0 ≤ c1) (hq0 : 0 < qq) (hqeq : (qq:ℝ) = g * m)
    (hH1 : mass qq ≤ (qq:ℝ) * c1) (hH2 : |coef qq| ≤ φg / φq^2)
    (hmn : 0 ≤ mass qq) :
    |coef qq| * mass qq ≤ c1 * ((g / φg) * (m / φm^2)) := by
  have hkey : (φg / φq^2) * (qq:ℝ) ≤ (g / φg) * (m / φm^2) := by
    rw [hqeq, div_mul_eq_mul_div, ← mul_div_mul_comm,
      div_le_div_iff₀ (by positivity : (0:ℝ) < φq^2) (by positivity : (0:ℝ) < φg * φm^2)]
    have hgm : (0:ℝ) ≤ g * m := by positivity
    calc (φg * (g * m)) * (φg * φm^2) = (φg * φm) * (φg * φm) * (g * m) := by ring
      _ ≤ φq * φq * (g * m) :=
          mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hle) hgm
      _ = (g * m) * φq^2 := by ring
  calc |coef qq| * mass qq
      ≤ (φg / φq^2) * ((qq:ℝ) * c1) := mul_le_mul hH2 hH1 hmn (by positivity)
    _ = c1 * ((φg / φq^2) * (qq:ℝ)) := by ring
    _ ≤ c1 * ((g / φg) * (m / φm^2)) := mul_le_mul_of_nonneg_left hkey hc1

/-- 分层核心：逐点放缩 + `q = gcd·(q/gcd)` 重排为除子和。 -/
theorem layering_core (n A : ℕ) (hn : n ≠ 0) (c1 : ℝ) (hc1 : 0 ≤ c1)
    (mass : ℕ → ℝ) (coef : ℕ → ℝ)
    (h1 : ∀ q : ℕ, 0 < q → mass q ≤ (q:ℝ) * c1)
    (h2 : ∀ q : ℕ, 0 < q → |coef q| ≤ (Nat.totient (Nat.gcd q n) : ℝ) / (Nat.totient q : ℝ)^2)
    (hm : ∀ q : ℕ, 0 < q → 0 ≤ mass q) :
    (∑ q ∈ Finset.Icc 1 A, |coef q| * mass q)
      ≤ c1 * ∑ d ∈ n.divisors, lowWt d *
          (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := by
  classical
  have hpt : ∀ q ∈ Finset.Icc 1 A, |coef q| * mass q ≤
      c1 * (lowWt (Nat.gcd q n) *
        ((q / Nat.gcd q n : ℝ) / ((Nat.totient (q / Nat.gcd q n) : ℕ) : ℝ)^2)) := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hg1 : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hq0
    have hgq : Nat.gcd q n ∣ q := Nat.gcd_dvd_left q n
    have hm1 : 0 < q / Nat.gcd q n := Nat.div_pos (Nat.le_of_dvd hq0 hgq) hg1
    have hφg : (0:ℝ) < Nat.totient (Nat.gcd q n) := by exact_mod_cast Nat.totient_pos.mpr hg1
    have hφm : (0:ℝ) < Nat.totient (q / Nat.gcd q n) := by
      exact_mod_cast Nat.totient_pos.mpr hm1
    have hφq : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hle : (Nat.totient (Nat.gcd q n) : ℝ) * (Nat.totient (q / Nat.gcd q n) : ℝ)
        ≤ (Nat.totient q : ℝ) := by
      have hsup := Nat.totient_super_multiplicative (Nat.gcd q n) (q / Nat.gcd q n)
      rw [show Nat.gcd q n * (q / Nat.gcd q n) = q from by
        rw [mul_comm]; exact Nat.div_mul_cancel hgq] at hsup
      exact_mod_cast hsup
    have hqeq : (q:ℝ) = (Nat.gcd q n : ℝ) * (q / Nat.gcd q n : ℝ) := by
      rw [mul_comm, div_mul_cancel₀ (q:ℝ) (by exact_mod_cast ne_of_gt hg1 :
        (Nat.gcd q n : ℝ) ≠ 0)]
    exact key_frac mass coef q (Nat.gcd q n : ℝ) (q / Nat.gcd q n : ℝ)
      (Nat.totient (Nat.gcd q n) : ℝ) (Nat.totient (q / Nat.gcd q n) : ℝ)
      (Nat.totient q : ℝ) (q:ℝ) c1
      (Nat.cast_pos.mpr hg1) (by positivity) hφg hφm hφq hle hc1 hq0 hqeq
      (h1 q hq0) (h2 q hq0) (hm q hq0)
  have hstep2 : (∑ q ∈ Finset.Icc 1 A,
        lowWt (Nat.gcd q n) *
          ((q / Nat.gcd q n : ℝ) / ((Nat.totient (q / Nat.gcd q n) : ℕ) : ℝ)^2))
      ≤ ∑ d ∈ n.divisors, lowWt d *
          (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := by
    have hinj : ∀ q ∈ Finset.Icc 1 A, ∀ q' ∈ Finset.Icc 1 A,
        (Nat.gcd q n, q / Nat.gcd q n) = (Nat.gcd q' n, q' / Nat.gcd q' n) → q = q' := by
      intro q _ q' _ hp
      have hd : Nat.gcd q n = Nat.gcd q' n := by simpa using congrArg Prod.fst hp
      have hmd : q / Nat.gcd q n = q' / Nat.gcd q' n := by simpa using congrArg Prod.snd hp
      have e1 : q = Nat.gcd q n * (q / Nat.gcd q n) := by
        rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q n)).symm
      have e2 : q' = Nat.gcd q' n * (q' / Nat.gcd q' n) := by
        rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q' n)).symm
      rw [e1, e2, hmd, hd]
    have hsub : (Finset.Icc 1 A).image (fun q : ℕ => (Nat.gcd q n, q / Nat.gcd q n))
        ⊆ (n.divisors ×ˢ Finset.Icc 1 A).filter (fun p : ℕ × ℕ => p.2 ≤ A / p.1) := by
      intro p hp
      obtain ⟨q, hq, hp'⟩ := Finset.mem_image.mp hp
      have hp1 : p.1 = Nat.gcd q n := by rw [← hp']
      have hp2 : p.2 = q / Nat.gcd q n := by rw [← hp']
      have hd : p.1 ∣ n := by rw [hp1]; exact Nat.gcd_dvd_right q n
      have hm1 : 1 ≤ p.2 := by
        rw [hp2]
        exact Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hq).1 (Nat.gcd_dvd_left q n))
          (Nat.gcd_pos_of_pos_left n (Finset.mem_Icc.mp hq).1)
      have hm2 : p.2 ≤ A / p.1 := by
        rw [hp1, hp2, Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left n (Finset.mem_Icc.mp hq).1),
          Nat.div_mul_cancel (Nat.gcd_dvd_left q n)]
        exact (Finset.mem_Icc.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, Finset.mem_Icc.mpr ⟨hm1, le_trans hm2
          (Nat.div_le_self A p.1)⟩⟩, hm2⟩
    have hnn : ∀ p ∈ (n.divisors ×ˢ Finset.Icc 1 A).filter (fun p : ℕ × ℕ => p.2 ≤ A / p.1),
        0 ≤ lowWt p.1 * ((p.2:ℝ) / ((Nat.totient p.2 : ℕ) : ℝ)^2) := by
      intro p hp
      obtain ⟨hp1, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hd, hmd⟩ := Finset.mem_product.mp hp1
      have hd1 : 0 < p.1 := by
        by_contra hcon
        push_neg at hcon
        have hp0 : p.1 = 0 := le_antisymm hcon (Nat.zero_le _)
        rw [hp0] at hd
        exact hn (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp hd).1)
      have ha : 0 ≤ lowWt p.1 := by unfold lowWt; positivity
      have hb : 0 ≤ (p.2:ℝ) / ((Nat.totient p.2 : ℕ) : ℝ)^2 := by positivity
      exact mul_nonneg ha hb
    have hIcc : ∀ d ∈ n.divisors,
        (Finset.Icc 1 A).filter (fun m => m ≤ A / d) = Finset.Icc 1 (A / d) := by
      intro d hd
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, hle⟩; exact ⟨h1, hle⟩
      · rintro ⟨h1, hle⟩
        exact ⟨⟨h1, le_trans hle (Nat.div_le_self A d)⟩, hle⟩
    calc (∑ q ∈ Finset.Icc 1 A,
            lowWt (Nat.gcd q n) *
              ((q / Nat.gcd q n : ℝ) / ((Nat.totient (q / Nat.gcd q n) : ℕ) : ℝ)^2))
        = ∑ p ∈ (Finset.Icc 1 A).image (fun q : ℕ => (Nat.gcd q n, q / Nat.gcd q n)),
            lowWt p.1 * ((p.2:ℝ) / ((Nat.totient p.2 : ℕ) : ℝ)^2) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [lowWt]
          rw [Nat.cast_div (Nat.gcd_dvd_left x n)
            (Nat.cast_ne_zero.mpr (ne_of_gt
              (Nat.gcd_pos_of_pos_left n (Finset.mem_Icc.mp hx).1)))]
      _ ≤ ∑ p ∈ (n.divisors ×ˢ Finset.Icc 1 A).filter (fun p : ℕ × ℕ => p.2 ≤ A / p.1),
            lowWt p.1 * ((p.2:ℝ) / ((Nat.totient p.2 : ℕ) : ℝ)^2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i hi _ => hnn i hi)
      _ = ∑ p ∈ n.divisors ×ˢ Finset.Icc 1 A,
            if p.2 ≤ A / p.1 then lowWt p.1 * ((p.2:ℝ) / ((Nat.totient p.2 : ℕ) : ℝ)^2) else 0 := by
          rw [← Finset.sum_filter]
      _ = ∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 A,
            if m ≤ A / d then lowWt d * ((m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) else 0 :=
          Finset.sum_product n.divisors (Finset.Icc 1 A) (fun p : ℕ × ℕ =>
            if p.2 ≤ A / p.1 then lowWt p.1 * ((p.2:ℝ) / ((Nat.totient p.2 : ℕ) : ℝ)^2) else 0)
      _ = ∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 (A / d),
            lowWt d * ((m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_filter, hIcc d hd]
      _ = ∑ d ∈ n.divisors, lowWt d *
              (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum]
  calc (∑ q ∈ Finset.Icc 1 A, |coef q| * mass q)
      ≤ ∑ q ∈ Finset.Icc 1 A, c1 * (lowWt (Nat.gcd q n) *
          ((q / Nat.gcd q n : ℝ) / ((Nat.totient (q / Nat.gcd q n) : ℕ) : ℝ)^2)) :=
        Finset.sum_le_sum fun q hq => hpt q hq
    _ = c1 * ∑ q ∈ Finset.Icc 1 A, lowWt (Nat.gcd q n) *
          ((q / Nat.gcd q n : ℝ) / ((Nat.totient (q / Nat.gcd q n) : ℕ) : ℝ)^2) := by
        rw [← Finset.mul_sum]
    _ ≤ c1 * ∑ d ∈ n.divisors, lowWt d *
          (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hstep2 hc1

/-- 低窗模型和的分层上界：H1 + H2 给出除子和 × `n^{5/6}/(2Qf)`. -/
theorem modelAbs_le_layered (n A : ℕ) (hn63 : 2^63 ≤ n) :
    ∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q
      ≤ ((n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ))) * ∑ d ∈ n.divisors, lowWt d *
          (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hsub : Finset.Ioc (Qf n) A ⊆ Finset.Icc 1 A := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨le_trans (Qf_pos n) (Finset.mem_Ioc.mp hq).1.le,
      (Finset.mem_Ioc.mp hq).2⟩
  have hc1 : 0 ≤ (n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ)) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  have hcore := layering_core n A hn0 _ hc1 (annMassOuter n) (modelCoeff n)
    (fun q hq => by
      have h := annMassOuter_le_decay n q hn63 hq
      rw [mul_div_assoc] at h
      exact h)
    (fun q hq => modelCoeff_abs_le n q hq)
    (fun q hq => annMassOuter_nonneg n q hn63 hq)
  have hrest : 0 ≤ ∑ q ∈ Finset.Icc 1 A \ Finset.Ioc (Qf n) A,
      |modelCoeff n q| * annMassOuter n q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (abs_nonneg _)
      (annMassOuter_nonneg n q hn63 ((Finset.mem_Icc.mp (Finset.mem_sdiff.mp hq).1).1))
  have hsplit2 : ∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q
      + ∑ q ∈ Finset.Icc 1 A \ Finset.Ioc (Qf n) A,
          |modelCoeff n q| * annMassOuter n q
      = ∑ q ∈ Finset.Icc 1 A, |modelCoeff n q| * annMassOuter n q := by
    rw [add_comm]
    exact Finset.sum_sdiff hsub
  calc ∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q
      ≤ ∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q
        + ∑ q ∈ Finset.Icc 1 A \ Finset.Ioc (Qf n) A,
          |modelCoeff n q| * annMassOuter n q :=
        le_add_of_nonneg_right hrest
    _ = ∑ q ∈ Finset.Icc 1 A, |modelCoeff n q| * annMassOuter n q := hsplit2
    _ ≤ ((n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ))) * ∑ d ∈ n.divisors, lowWt d *
          (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := hcore

/-- 内层 `T` 和经 `tb_sum_totient_sq_le_eight` 控制在 `8·lowWindowSum`. -/
theorem divisorsT_le_lowWindowSum (n A : ℕ) :
    ∑ d ∈ n.divisors, lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2)
      ≤ 8 * lowWindowSum n A := by
  classical
  have hpos : ∀ d ∈ n.divisors, 0 < d := by
    intro d hd
    have hd0 : d ≠ 0 := by
      intro h
      subst h
      exact (Nat.mem_divisors.mp hd).2 (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp hd).1)
    exact Nat.pos_of_ne_zero hd0
  have hzero : ∀ d ∈ n.divisors, A < d →
      lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) = 0 := by
    intro d _ hlt
    have hA0 : A / d = 0 := Nat.div_eq_of_lt hlt
    simp [hA0]
  have hsplit : ∑ d ∈ n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (A:ℝ)),
      lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2)
      = ∑ d ∈ n.divisors, lowWt d * (∑ m ∈ Finset.Icc 1 (A / d),
          (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hnot
    refine hzero d hd ?_
    by_contra hcon
    exact hnot (Finset.mem_filter.mpr ⟨hd, by exact_mod_cast (le_of_not_gt hcon)⟩)
  have hT : ∀ d ∈ n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (A:ℝ)),
      lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2)
        ≤ lowWt d * (8 * (1 + Real.log ((A:ℝ) / (d:ℝ)))) := by
    intro d hd
    obtain ⟨hd0, hdA⟩ := Finset.mem_filter.mp hd
    have hdA' : d ≤ A := by exact_mod_cast hdA
    have hd1 : 1 ≤ A / d := Nat.div_pos hdA' (hpos d hd0)
    have hdpos : 0 < d := hpos d hd0
    have hT8 := tb_sum_totient_sq_le_eight (A / d)
    have h3 : ((A / d : ℕ) : ℝ) ≤ (A:ℝ) / (d:ℝ) := by
      rw [show ((A / d : ℕ) : ℝ) = ((A / d : ℕ) : ℝ) / 1 from (div_one _).symm,
        div_le_div_iff₀ (by norm_num : (0:ℝ) < 1) (Nat.cast_pos.mpr hdpos)]
      have h2 := Nat.div_mul_le_self A d
      rw [mul_one]
      exact_mod_cast h2
    have hlog : Real.log ((A / d : ℕ) : ℝ) ≤ Real.log ((A:ℝ) / (d:ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hd1) h3
    have hwt : 0 ≤ lowWt d := by unfold lowWt; positivity
    calc lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2)
        ≤ lowWt d * (8 * (1 + Real.log ((A / d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hT8 hwt
      _ ≤ lowWt d * (8 * (1 + Real.log ((A:ℝ) / (d:ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hwt
          have h8 : 8 * (1 + Real.log ((A / d : ℕ) : ℝ))
              ≤ 8 * (1 + Real.log ((A:ℝ) / (d:ℝ))) := by linarith
          exact h8
  have hkey : ∑ d ∈ n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (A:ℝ)),
      lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2)
      ≤ 8 * lowWindowSum n A := by
    calc ∑ d ∈ n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (A:ℝ)),
        lowWt d * (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2)
        ≤ ∑ d ∈ n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (A:ℝ)),
            lowWt d * (8 * (1 + Real.log ((A:ℝ) / (d:ℝ)))) := Finset.sum_le_sum hT
      _ = 8 * ∑ d ∈ n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (A:ℝ)),
            lowWt d * (1 + Real.log ((A:ℝ) / (d:ℝ))) := by
          have h8 : ∀ d : ℕ, lowWt d * (8 * (1 + Real.log ((A:ℝ) / (d:ℝ))))
              = 8 * (lowWt d * (1 + Real.log ((A:ℝ) / (d:ℝ)))) := fun d => by ring
          simp only [h8]
          rw [← Finset.mul_sum]
      _ = 8 * lowWindowSum n A := rfl
  rw [← hsplit]
  exact hkey

/-- 模型和的显式常数上界：`≤ 2000·n/Qf(n)`（对 `A ≤ Q1f`）。 -/
theorem modelAbs_le_const (n A : ℕ) (hn63 : 2^63 ≤ n) (hA : A ≤ Q1f n) :
    ∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q
      ≤ (2000:ℝ) * (n:ℝ) / (Qf n:ℝ) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num : (1:ℕ) ≤ 2^63) hn63
  have hn0r : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn63
  have hQ0 : (0:ℝ) < (Qf n:ℝ) := by exact_mod_cast Qf_pos n
  have hlay := modelAbs_le_layered n A hn63
  have hdiv := divisorsT_le_lowWindowSum n A
  have hlp := lowWindowSum_le_quarter_pow n (by omega : n ≠ 0) (A:ℝ) (Nat.cast_nonneg A)
  have hg := goldG_bound n hn1
  have hgold : ∑ k ∈ n.divisors, ((k:ℝ)^(3/4:ℝ) / ((Nat.totient k : ℕ) : ℝ)) = goldG n := rfl
  -- ln 2 > 1/2
  have hln2 : (1/2:ℝ) < Real.log 2 := by
    have he3 : (Real.exp 1 : ℝ) < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
    have hs : (Real.exp (1/2:ℝ))^2 = Real.exp 1 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hpos : 0 ≤ Real.exp (1/2:ℝ) := Real.exp_nonneg _
    have hlt : Real.exp (1/2:ℝ) < 2 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2:ℝ) * 2 ≤ (Real.exp (1/2:ℝ)) * (Real.exp (1/2:ℝ)) :=
        mul_le_mul hcon hcon (by norm_num) hpos
      rw [← pow_two, ← pow_two] at hge
      rw [hs] at hge
      norm_num at hge
      linarith
    have h2e : Real.exp (Real.log 2) = (2:ℝ) := Real.exp_log (by norm_num)
    have hlt2 : Real.exp (1/2:ℝ) < Real.exp (Real.log 2) := by rw [h2e]; exact hlt
    exact Real.exp_lt_exp.mp hlt2
  -- A^{1/4} ≤ n^{1/12}
  have hA1f : (A:ℝ)^(1/4:ℝ) ≤ (n:ℝ)^(1/12:ℝ) := by
    have hQ1 : ((Q1f n : ℕ) : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    have hAf : (A:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := le_trans (by exact_mod_cast hA) hQ1
    have h := Real.rpow_le_rpow (by positivity) hAf (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.rpow_mul hn0r.le, show (1/3:ℝ) * (1/4:ℝ) = 1/12 from by norm_num] at h
  -- lowWindowSum ≤ (2039/5)·n^{1/6}
  have hls : lowWindowSum n A ≤ (2039:ℝ)/5 * (n:ℝ)^(1/6:ℝ) := by
    rw [hgold] at hlp
    have he34 : (4:ℝ) / Real.exp (3/4:ℝ) ≤ 2 := by
      have h2 : (2:ℝ) < Real.exp (3/4:ℝ) := by
        have h1 : Real.log 2 < (3/4:ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hexp := Real.exp_lt_exp.mpr h1
        rwa [Real.exp_log (by norm_num)] at hexp
      rw [show (2:ℝ) = 2/1 from (div_one 2).symm,
        div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1)]
      linarith
    have hfac : (4:ℝ)/Real.exp (3/4:ℝ) * (A:ℝ)^(1/4:ℝ) ≤ 2 * (n:ℝ)^(1/12:ℝ) := by
      calc (4:ℝ)/Real.exp (3/4:ℝ) * (A:ℝ)^(1/4:ℝ)
          ≤ (4:ℝ)/Real.exp (3/4:ℝ) * (n:ℝ)^(1/12:ℝ) :=
            mul_le_mul_of_nonneg_left hA1f (by positivity)
        _ ≤ 2 * (n:ℝ)^(1/12:ℝ) := mul_le_mul_of_nonneg_right he34 (by positivity)
    calc lowWindowSum n A ≤ (4:ℝ)/Real.exp (3/4:ℝ) * (A:ℝ)^(1/4:ℝ) * goldG n := hlp
      _ ≤ 2 * (n:ℝ)^(1/12:ℝ) * goldG n :=
          mul_le_mul_of_nonneg_right hfac (le_of_lt (goldG_pos n hn1))
      _ ≤ 2 * (n:ℝ)^(1/12:ℝ) * ((2039:ℝ)/10 * (n:ℝ)^(1/12:ℝ)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (2039:ℝ)/5 * (n:ℝ)^(1/6:ℝ) := by
          have hrw : (n:ℝ)^(1/12:ℝ) * (n:ℝ)^(1/12:ℝ) = (n:ℝ)^(1/6:ℝ) := by
            rw [← Real.rpow_add hn0r]; congr 1; norm_num
          calc 2 * (n:ℝ)^(1/12:ℝ) * ((2039:ℝ)/10 * (n:ℝ)^(1/12:ℝ))
              = (2039:ℝ)/5 * ((n:ℝ)^(1/12:ℝ) * (n:ℝ)^(1/12:ℝ)) := by ring
            _ = (2039:ℝ)/5 * (n:ℝ)^(1/6:ℝ) := by rw [hrw]
  calc ∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q
      ≤ ((n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ))) * ∑ d ∈ n.divisors, lowWt d *
          (∑ m ∈ Finset.Icc 1 (A / d), (m:ℝ) / ((Nat.totient m : ℕ) : ℝ)^2) := hlay
    _ ≤ ((n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ))) * (8 * lowWindowSum n A) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ ((n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ))) * (8 * ((2039:ℝ)/5 * (n:ℝ)^(1/6:ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hls (by norm_num)) (by positivity)
    _ ≤ (2000:ℝ) * (n:ℝ) / (Qf n:ℝ) := by
        have hQne : (Qf n:ℝ) ≠ 0 := hQ0.ne'
        have hrpow : (n:ℝ)^(5/6:ℝ) * (n:ℝ)^(1/6:ℝ) = (n:ℝ) := by
          rw [← Real.rpow_add hn0r, show (5/6:ℝ) + (1/6:ℝ) = 1 from by norm_num,
            Real.rpow_one]
        have hmid : ((n:ℝ)^(5/6:ℝ) / ((2:ℝ) * (Qf n:ℝ))) * (8 * ((2039:ℝ)/5 * (n:ℝ)^(1/6:ℝ)))
            = ((16312:ℝ)/10) * ((n:ℝ)^(5/6:ℝ) * (n:ℝ)^(1/6:ℝ)) / (Qf n:ℝ) := by
          field_simp
          ring
        rw [hmid, hrpow]
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (16312:ℝ)/10 ≤ 2000) hn0r.le) hQ0.le

end ModelLayering

/-! ## 对角项上界 -/

section DiagBound

/-- 除法交叉相乘便捷形式。 -/
theorem div_le_iff_of_pos {a b c : ℝ} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have h : a / b ≤ c / 1 ↔ a * 1 ≤ c * b := div_le_div_iff₀ hb (by norm_num)
  rw [div_one, mul_one] at h
  exact h

theorem le_div_iff_of_pos {a b c : ℝ} (hb : 0 < b) : a ≤ c / b ↔ a * b ≤ c := by
  have h : a / 1 ≤ c / b ↔ a * b ≤ c * 1 := div_le_div_iff₀ (by norm_num) hb
  rw [div_one, mul_one] at h
  exact h

/-- `ln 2 > 1/2`（由 `e < 3 < 4`）。 -/
lemma log_two_gt_half : (1/2:ℝ) < Real.log 2 := by
  have he3 : (Real.exp 1 : ℝ) < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hs : (Real.exp (1/2:ℝ))^2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hpos : 0 ≤ Real.exp (1/2:ℝ) := Real.exp_nonneg _
  have hlt : Real.exp (1/2:ℝ) < 2 := by
    by_contra hcon
    push_neg at hcon
    have hge : (2:ℝ) * 2 ≤ (Real.exp (1/2:ℝ)) * (Real.exp (1/2:ℝ)) :=
      mul_le_mul hcon hcon (by norm_num) hpos
    rw [← pow_two, ← pow_two] at hge
    rw [hs] at hge
    norm_num at hge
    linarith
  have h2e : Real.exp (Real.log 2) = (2:ℝ) := Real.exp_log (by norm_num)
  have hlt2 : Real.exp (1/2:ℝ) < Real.exp (Real.log 2) := by rw [h2e]; exact hlt
  exact Real.exp_lt_exp.mp hlt2

lemma GW_le_log_of_le (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n) : GW k ≤ Real.log (n:ℝ) := by
  have hn1 : (1:ℝ) < (n:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℕ) < 2) hn)
  unfold GW
  split
  · rename_i hp
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact le_of_lt (Real.log_pos hn1)

lemma goldbachConv_self_le (n : ℕ) (hn : 2 ≤ n) :
    goldbachConv n n ≤ ((n:ℝ) + 1) * (Real.log (n:ℝ))^2 := by
  have hnlog : 0 ≤ Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hn))
  unfold goldbachConv
  have hbound : ∀ i ∈ (Finset.range (n+1)).filter (fun i => i ≤ n ∧ n - i ≤ n),
      GW i * GW (n - i) ≤ (Real.log (n:ℝ))^2 := by
    intro i hi
    have hi1 : i ≤ n := (Finset.mem_filter.mp hi).2.1
    have hi2 : n - i ≤ n := (Finset.mem_filter.mp hi).2.2
    have h1 := GW_le_log_of_le n hn hi1
    have h2 := GW_le_log_of_le n hn hi2
    calc GW i * GW (n-i) ≤ Real.log (n:ℝ) * Real.log (n:ℝ) :=
          mul_le_mul h1 h2 (GW_nonneg (n-i)) hnlog
      _ = (Real.log (n:ℝ))^2 := (pow_two (Real.log (n:ℝ))).symm
  have hcard : ((Finset.range (n+1)).filter (fun i => i ≤ n ∧ n - i ≤ n)).card ≤ n + 1 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_range _).le
  calc ∑ i ∈ (Finset.range (n+1)).filter (fun i => i ≤ n ∧ n - i ≤ n), GW i * GW (n - i)
      ≤ ∑ i ∈ (Finset.range (n+1)).filter (fun i => i ≤ n ∧ n - i ≤ n), (Real.log (n:ℝ))^2 :=
        Finset.sum_le_sum hbound
    _ = ((Finset.range (n+1)).filter (fun i => i ≤ n ∧ n - i ≤ n)).card • ((Real.log (n:ℝ))^2) := by
        rw [Finset.sum_const]
    _ ≤ ((n+1:ℕ):ℝ) * ((Real.log (n:ℝ))^2) := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast hcard
    _ ≤ ((n:ℝ) + 1) * ((Real.log (n:ℝ))^2) := by
        rw [Nat.cast_add_one]

/-- `(annInt 0 B).re` 恰为 `B ∩ (0,1]` 的测度。 -/
theorem annInt_zero_re_eq (B : Set ℝ) (hB : MeasurableSet B) :
    (annInt 0 B).re = (MeasureTheory.volume (B ∩ Set.Ioc (0:ℝ) 1)).toReal := by
  have hcongr : Set.EqOn (fun t => B.indicator (fun t' => GE ((0:ℝ)*t')) t)
      (fun t => ((B.indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ)) (Set.uIcc (0:ℝ) 1) := by
    intro t _
    by_cases ht : t ∈ B
    · simp [ht, GE_zero, zero_mul]
    · simp [ht]
  have h0 : annInt 0 B
      = intervalIntegral (fun t => B.indicator (fun t' => GE ((0:ℝ)*t')) t) (0:ℝ) 1
        MeasureTheory.volume := rfl
  rw [h0, intervalIntegral.integral_congr
      (f := fun t => B.indicator (fun t' => GE ((0:ℝ)*t')) t)
      (g := fun t => ((B.indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ)) hcongr,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_complex_ofReal, Complex.ofReal_re,
    MeasureTheory.setIntegral_indicator hB, MeasureTheory.setIntegral_const (1:ℝ),
    smul_eq_mul, mul_one, Set.inter_comm, MeasureTheory.measureReal_def]

theorem annInt_zero_re_le (B : Set ℝ) (hB : MeasurableSet B) (C : ℝ) (hC : 0 ≤ C)
    (hvol : MeasureTheory.volume B ≤ ENNReal.ofReal C) :
    (annInt 0 B).re ≤ C := by
  rw [annInt_zero_re_eq B hB]
  have h2 : MeasureTheory.volume (B ∩ Set.Ioc (0:ℝ) 1) ≤ ENNReal.ofReal C :=
    le_trans (MeasureTheory.measure_mono (Set.inter_subset_left : B ∩ _ ⊆ B)) hvol
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have h3 := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 h2
  rwa [ENNReal.toReal_ofReal hC] at h3

/-- `wideArcsRegion` 的测度 ≤ `Q1·4H/n`。 -/
theorem volume_wideArcs_le (n : ℕ) (hn : 2^63 ≤ n) :
    MeasureTheory.volume (wideArcsRegion n)
      ≤ ENNReal.ofReal ((Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ))) := by
  have hn0 : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have hQ1pos : (1:ℕ) ≤ Q1f n := by
    have h1 := Qf_pos n
    have h2 := Qf_lt_Q1f n hn
    omega
  have hQ1rpos : (0:ℝ) < (Q1f n:ℝ) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hQ1pos)
  have hQfrpos : (0:ℝ) < (Qf n:ℝ) := by exact_mod_cast Qf_pos n
  have hHfpos : (0:ℝ) < (Hf n:ℝ) := by
    have h1 : (Hf n:ℝ) = 256 * ((Q1f n:ℝ) * (Qf n:ℝ)) := by
      unfold Hf; push_cast; ring
    rw [h1]
    exact mul_pos (by norm_num) (mul_pos hQ1rpos hQfrpos)
  have hsub : wideArcsRegion n ⊆ ⋃ q ∈ Finset.Icc 1 (Q1f n),
      ⋃ a ∈ Finset.Icc 0 q, Metric.closedBall ((a:ℝ)/(q:ℝ)) ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))) := by
    intro t ht
    simp only [wideArcsRegion, Set.mem_ofPred_eq] at ht
    obtain ⟨q, a, hq1, hq2, ha, hcop, hle⟩ := ht
    refine Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq2⟩,
      Set.mem_iUnion₂.mpr ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a, ha⟩, ?_⟩⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hle
  calc MeasureTheory.volume (wideArcsRegion n)
      ≤ MeasureTheory.volume (⋃ q ∈ Finset.Icc 1 (Q1f n),
          ⋃ a ∈ Finset.Icc 0 q, Metric.closedBall ((a:ℝ)/(q:ℝ)) ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q1f n),
          MeasureTheory.volume (⋃ a ∈ Finset.Icc 0 q,
            Metric.closedBall ((a:ℝ)/(q:ℝ)) ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q1f n), ∑ a ∈ Finset.Icc 0 q,
          MeasureTheory.volume (Metric.closedBall ((a:ℝ)/(q:ℝ)) ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) :=
        Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ q ∈ Finset.Icc 1 (Q1f n), ∑ a ∈ Finset.Icc 0 q,
          ENNReal.ofReal (2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Real.closedBall_eq_Icc, Real.volume_Icc]
          congr 1
          ring
    _ = ENNReal.ofReal (∑ q ∈ Finset.Icc 1 (Q1f n), ∑ a ∈ Finset.Icc 0 q,
            2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun q _ => Finset.sum_nonneg fun a _ =>
              mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
                (div_nonneg hHfpos.le (mul_nonneg (Nat.cast_nonneg q) hn0.le))]
          exact Finset.sum_congr rfl fun q _ =>
            (ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
              (div_nonneg hHfpos.le (mul_nonneg (Nat.cast_nonneg q) hn0.le))).symm
    _ ≤ ENNReal.ofReal ((Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : ∀ q ∈ Finset.Icc 1 (Q1f n),
              (∑ a ∈ Finset.Icc 0 q, 2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                ≤ 4 * (Hf n:ℝ) / (n:ℝ) := by
            intro q hq
            have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
            have hq0 : (0:ℝ) < (q:ℝ) := lt_of_lt_of_le (by norm_num) hq1
            have hqn : (q:ℝ) ≠ 0 := hq0.ne'
            have hnn : (n:ℝ) ≠ 0 := hn0.ne'
            have hcard : (∑ a ∈ Finset.Icc 0 q, 2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                = ((q:ℝ) + 1) * (2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero,
                Nat.cast_add_one]
            have hle2 : ((q:ℝ) + 1) / (q:ℝ) ≤ 2 := by
              rw [div_le_iff_of_pos hq0]
              linarith
            have hsplit2 : ((q:ℝ) + 1) * (2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ))))
                = (2 * (Hf n:ℝ)/(n:ℝ)) * (((q:ℝ)+1)/(q:ℝ)) := by
              field_simp
            rw [hcard, hsplit2]
            calc (2 * (Hf n:ℝ)/(n:ℝ)) * (((q:ℝ)+1)/(q:ℝ))
                ≤ (2 * (Hf n:ℝ)/(n:ℝ)) * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
              _ = 4 * (Hf n:ℝ)/(n:ℝ) := by ring
          calc ∑ q ∈ Finset.Icc 1 (Q1f n), ∑ a ∈ Finset.Icc 0 q,
                2 * ((Hf n:ℝ)/((q:ℝ)*(n:ℝ)))
              ≤ ∑ q ∈ Finset.Icc 1 (Q1f n), (4 * (Hf n:ℝ) / (n:ℝ)) :=
                Finset.sum_le_sum hstep
            _ = (Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
                  Nat.add_sub_cancel_right]

/-- 对角项上界：`G(n)·(annInt 0 B).re ≤ 1.1e10·n^{5/6}`。 -/
theorem diag_annInt_le (n : ℕ) (hn : 2^63 ≤ n) :
    goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re
      ≤ (11000000000:ℝ) * (n:ℝ)^(5/6:ℝ) := by
  have hn2 : 2 ≤ n := le_trans (by norm_num : (2:ℕ) ≤ 2^63) hn
  have hn1 : 1 ≤ n := le_trans (by norm_num : (1:ℕ) ≤ 2^63) hn
  have hn0r : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn
  have hln0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hln2 := log_two_gt_half
  have hln2pos : (0:ℝ) < Real.log 2 := lt_of_le_of_lt (by norm_num) hln2
  -- Qf ≤ 16·ln²n
  have hQf16 : (Qf n:ℝ) ≤ 16 * (Real.log (n:ℝ))^2 := by
    have hk : (Nat.log 2 (n+2) : ℝ) ≤ Real.log ((n+2:ℕ):ℝ) / Real.log 2 := by
      have hkey : (Nat.log 2 (n+2) : ℝ) * Real.log 2 ≤ Real.log ((n+2:ℕ):ℝ) := by
        have hpow := Nat.pow_log_le_self 2 (by omega : (n+2) ≠ 0)
        have hcast : ((2:ℕ)^(Nat.log 2 (n+2)) : ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast hpow
        have hmono := Real.log_le_log (by positivity) hcast
        rwa [Real.log_pow] at hmono
      calc (Nat.log 2 (n+2) : ℝ)
          = (Nat.log 2 (n+2) : ℝ) * Real.log 2 / Real.log 2 := by field_simp
        _ ≤ Real.log ((n+2:ℕ):ℝ) / Real.log 2 :=
            div_le_div_of_nonneg_right hkey hln2pos.le
    have hn2le : Real.log ((n+2:ℕ):ℝ) ≤ 2 * Real.log (n:ℝ) := by
      have hle : ((n+2:ℕ):ℝ) ≤ (n:ℝ)^2 := by
        push_cast
        have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
        nlinarith
      exact le_trans (Real.log_le_log (by positivity) hle)
        (by rw [Real.log_pow]; push_cast; linarith)
    have hprod : (Nat.log 2 (n+2) : ℝ) ≤ 4 * Real.log (n:ℝ) := by
      calc (Nat.log 2 (n+2) : ℝ) ≤ Real.log ((n+2:ℕ):ℝ) / Real.log 2 := hk
        _ ≤ (2 * Real.log (n:ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right hn2le hln2pos.le
        _ ≤ 4 * Real.log (n:ℝ) := by
            have hinv : (1:ℝ) / Real.log 2 ≤ 2 :=
              (div_le_iff_of_pos hln2pos).mpr (by linarith [log_two_gt_half])
            have hpos : 0 ≤ 2 * Real.log (n:ℝ) := mul_nonneg (by norm_num) hln0
            have hsplit : (2 * Real.log (n:ℝ)) / Real.log 2
                = (2 * Real.log (n:ℝ)) * (1 / Real.log 2) := by ring
            rw [hsplit]
            calc (2 * Real.log (n:ℝ)) * (1 / Real.log 2)
                ≤ (2 * Real.log (n:ℝ)) * 2 := mul_le_mul_of_nonneg_left hinv hpos
              _ = 4 * Real.log (n:ℝ) := by ring
    have hsq : ((Nat.log 2 (n+2) : ℝ))^2 ≤ (4 * Real.log (n:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    have hcast : ((Qf n : ℕ) : ℝ) = ((Nat.log 2 (n+2) : ℕ) : ℝ)^2 := by
      unfold Qf; push_cast; ring
    rw [hcast]
    refine le_trans hsq ?_
    rw [mul_pow]
    norm_num
  -- ln⁴n ≤ 331776·n^{1/6}
  have hln4 : (Real.log (n:ℝ))^4 ≤ 331776 * (n:ℝ)^(1/6:ℝ) := by
    have hge1 : (1:ℝ) ≤ (n:ℝ)^(1/24:ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
        (show (1:ℝ) ≤ (n:ℝ) from by exact_mod_cast hn1)
        (by norm_num : (0:ℝ) ≤ 1/24)
      rwa [Real.one_rpow] at h
    have h24 : (Real.log (n:ℝ)) ≤ 24 * (n:ℝ)^(1/24:ℝ) := by
      have h1 : Real.log ((n:ℝ)^(1/24:ℝ)) ≤ (n:ℝ)^(1/24:ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0r (1/24:ℝ))
      rw [Real.log_rpow hn0r (1/24:ℝ)] at h1
      have h2 : (1:ℝ)/24 * Real.log (n:ℝ) < (n:ℝ)^(1/24:ℝ) :=
        lt_of_le_of_lt h1 (by linarith : (n:ℝ)^(1/24:ℝ) - 1 < (n:ℝ)^(1/24:ℝ))
      linarith
    have h4 : (Real.log (n:ℝ))^4 ≤ (24 * (n:ℝ)^(1/24:ℝ))^4 :=
      pow_le_pow_left₀ hln0 h24 4
    have h6 : ((n:ℝ)^(1/24:ℝ))^4 = (n:ℝ)^(1/6:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]
      norm_num
    rw [mul_pow, show (24:ℝ)^4 = 331776 from by norm_num, h6] at h4
    exact h4
  -- B 的测度控制
  have hBsub : remainderRegion n \ innerRegion n ⊆ wideArcsRegion n := by
    unfold remainderRegion
    exact Set.diff_subset.trans (Set.diff_subset.trans Set.diff_subset)
  have hBmeas : MeasurableSet (remainderRegion n \ innerRegion n) :=
    (measurableSet_remainderRegion n).diff (measurableSet_innerRegion n)
  have hvol : MeasureTheory.volume (remainderRegion n \ innerRegion n)
      ≤ ENNReal.ofReal ((Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ))) :=
    le_trans (MeasureTheory.measure_mono hBsub) (volume_wideArcs_le n hn)
  have hre : (annInt 0 (remainderRegion n \ innerRegion n)).re
      ≤ (Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ)) :=
    annInt_zero_re_le _ hBmeas _ (by positivity) hvol
  have hdiagpos : 0 ≤ (annInt 0 (remainderRegion n \ innerRegion n)).re := by
    rw [annInt_zero_re_eq (remainderRegion n \ innerRegion n) hBmeas]
    exact ENNReal.toReal_nonneg
  -- μ ≤ 16384·ln²n/n^{1/3}
  have hmu : (Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ))
      ≤ (16384:ℝ) * (Real.log (n:ℝ))^2 / (n:ℝ)^(1/3:ℝ) := by
    have hQ1 : ((Q1f n : ℕ) : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    have hHf : (Hf n:ℝ) = 256 * ((Q1f n:ℝ) * (Qf n:ℝ)) := by
      unfold Hf; push_cast; ring
    have hQ1sq : ((Q1f n:ℝ))^2 ≤ (n:ℝ)^(2/3:ℝ) := by
      have h := pow_le_pow_left₀ (by positivity) hQ1 2
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0r.le] at h
      norm_num at h
      rw [← Real.rpow_natCast]
      norm_num
      exact h
    have hprod : (Q1f n:ℝ)^2 * (Qf n:ℝ) ≤ (n:ℝ)^(2/3:ℝ) * (16 * (Real.log (n:ℝ))^2) :=
      mul_le_mul hQ1sq hQf16 (by positivity) (by positivity)
    have hdiv : (n:ℝ)^(2/3:ℝ) / (n:ℝ) = 1 / (n:ℝ)^(1/3:ℝ) := by
      have hstep : (n:ℝ)^(2/3:ℝ) / (n:ℝ) = (n:ℝ)^(2/3:ℝ) / (n:ℝ)^(1:ℝ) := by
        rw [Real.rpow_one]
      rw [hstep, ← Real.rpow_sub hn0r, show (2/3:ℝ) - 1 = -(1/3:ℝ) from by norm_num,
        Real.rpow_neg hn0r.le, inv_eq_one_div]
    have hexpand : (Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ))
        = 1024 * ((Q1f n:ℝ)^2 * (Qf n:ℝ)) / (n:ℝ) := by
      rw [hHf]; field_simp; ring
    rw [hexpand]
    calc 1024 * ((Q1f n:ℝ)^2 * (Qf n:ℝ)) / (n:ℝ)
        ≤ 1024 * ((n:ℝ)^(2/3:ℝ) * (16 * (Real.log (n:ℝ))^2)) / (n:ℝ) :=
          (div_le_div_iff₀ hn0r hn0r).mpr
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod (by norm_num)) hn0r.le)
      _ = 16384 * (Real.log (n:ℝ))^2 * ((n:ℝ)^(2/3:ℝ) / (n:ℝ)) := by ring
      _ = 16384 * (Real.log (n:ℝ))^2 / (n:ℝ)^(1/3:ℝ) := by rw [hdiv]; ring
  -- 最终组合
  have hG := goldbachConv_self_le n hn2
  calc goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re
      ≤ ((n:ℝ) + 1) * (Real.log (n:ℝ))^2 * ((Q1f n:ℝ) * (4 * (Hf n:ℝ) / (n:ℝ))) :=
        mul_le_mul hG hre hdiagpos (by positivity)
    _ ≤ (2 * (n:ℝ)) * (Real.log (n:ℝ))^2 *
          ((16384:ℝ) * (Real.log (n:ℝ))^2 / (n:ℝ)^(1/3:ℝ)) := by
          refine mul_le_mul ?_ hmu (by positivity) (by positivity)
          have h1r : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
          have hle : (n:ℝ) + 1 ≤ 2 * (n:ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (32768:ℝ) * ((Real.log (n:ℝ))^4) * ((n:ℝ) / (n:ℝ)^(1/3:ℝ)) := by ring
    _ ≤ (32768:ℝ) * (331776 * (n:ℝ)^(1/6:ℝ)) * ((n:ℝ) / (n:ℝ)^(1/3:ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hln4 (by positivity))
            (by positivity)
    _ ≤ (11000000000:ℝ) * (n:ℝ)^(5/6:ℝ) := by
          have hsplit : (n:ℝ) / (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(2/3:ℝ) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hn0r _).ne', ← Real.rpow_add hn0r,
              show (2/3:ℝ) + (1/3:ℝ) = 1 from by norm_num, Real.rpow_one]
          have hpow : (n:ℝ)^(1/6:ℝ) * ((n:ℝ) / (n:ℝ)^(1/3:ℝ)) = (n:ℝ)^(5/6:ℝ) := by
            rw [hsplit, ← Real.rpow_add hn0r]
            congr 1
            norm_num
          have hval : (32768:ℝ) * 331776 ≤ 11000000000 := by norm_num
          calc (32768:ℝ) * (331776 * (n:ℝ)^(1/6:ℝ)) * ((n:ℝ) / (n:ℝ)^(1/3:ℝ))
              = (32768 * 331776) * ((n:ℝ)^(1/6:ℝ) * ((n:ℝ) / (n:ℝ)^(1/3:ℝ))) := by ring
            _ ≤ (11000000000:ℝ) * (n:ℝ)^(5/6:ℝ) := by
                rw [hpow]
                exact mul_le_mul hval (le_refl _) (Real.rpow_nonneg hn0r.le (5/6:ℝ))
                  (by positivity)

end DiagBound

/-! ## hlow 渐近装配：wideAnnulusModelFloor 对大 n 无条件成立 -/

section Asymptotic

/-- **渐近模型 floor**：对每个 `e > 0`，存在 `N` 使得所有 `n ≥ N` 满足
`WideAnnulusModelFloor n e`。对角项 `G(n)·μ(B) = O(n^{5/6})` 渐近消失，
而模型和 `|Σ| ≤ 2000n/Qf(n)` 亦然，故 `hlow` 对所有截断 `A` 成立。 -/
theorem wideAnnulusModelFloor_asymptotic (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → WideAnnulusModelFloor n e := by
  classical
  have hne : (e:ℝ) ≠ 0 := he.ne'
  have hln2pos : (0:ℝ) < Real.log 2 := lt_of_le_of_lt (by norm_num) log_two_gt_half
  have hln2ne : Real.log 2 ≠ 0 := hln2pos.ne'
  have hinv : (0:ℝ) < 1/e := div_pos (by norm_num) he
  set K : ℕ := 1200 + 40 * Nat.ceil (1/e) with hKdef
  have hKcast : (K:ℝ) = 1200 + 40 * ((Nat.ceil (1/e) : ℕ) : ℝ) := by
    rw [hKdef]; push_cast; ring
  have hKceil : (1:ℝ)/e ≤ ((Nat.ceil (1/e) : ℕ) : ℝ) := Nat.le_ceil _
  have hK63 : 63 ≤ K := by
    have h1 : (1200:ℕ) ≤ K := by rw [hKdef]; omega
    omega
  refine ⟨2^K, fun n hnN => ?_⟩
  have hn63 : 2^63 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2) hK63) hnN
  have hn0r : (0:ℝ) < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 2^63) hn63
  have hQ : Qf n < Q1f n := Qf_lt_Q1f n hn63
  -- (a) K² ≥ 28000/e，从而 Qf n ≥ 28000/e
  have hKa : (28000:ℝ) / e ≤ (K:ℝ)^2 := by
    rw [div_le_iff_of_pos he]
    by_cases he20 : e ≤ 1/20
    · have h1 : (40:ℝ) * (1/e) ≤ 40 * ((Nat.ceil (1/e) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hKceil (by norm_num : (0:ℝ) ≤ 40)
      have hK1 : (40:ℝ)/e ≤ (K:ℝ) := by
        rw [show (40:ℝ)/e = 40 * (1/e) from by ring]
        linarith [h1, hKcast]
      have h2 : ((40:ℝ)/e)^2 * e ≤ (K:ℝ)^2 * e :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg (by norm_num) he.le) hK1 2) he.le
      have h5 : ((40:ℝ)/e)^2 * e = 1600/e := by field_simp; norm_num
      have h6' : (28000:ℝ) ≤ 1600/e := by
        refine (le_div_iff_of_pos he).mpr ?_
        calc 28000 * e ≤ 28000 * (1/20) := mul_le_mul_of_nonneg_left he20 (by norm_num)
          _ ≤ 1600 := by norm_num
      rw [h5] at h2
      linarith [h2, h6']
    · have hceil1 : 1 ≤ Nat.ceil (1/e) := (Nat.one_le_ceil_iff).mpr (div_pos (by norm_num) he)
      have hceil1r : (1:ℝ) ≤ ((Nat.ceil (1/e) : ℕ) : ℝ) := by exact_mod_cast hceil1
      have hK1 : (1240:ℝ) ≤ (K:ℝ) := by linarith [hKcast, hceil1r]
      have h5 : (1:ℝ)/20 ≤ e := by linarith [he20]
      have h2 : (1240:ℝ)^2 * ((1:ℝ)/20) ≤ (K:ℝ)^2 * e :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hK1 2) h5
          (by positivity) (by positivity)
      have h6 : (28000:ℝ) ≤ (1240:ℝ)^2 * ((1:ℝ)/20) := by norm_num
      linarith [h2, h6]
  have hQfge : (28000:ℝ) / e ≤ (Qf n:ℝ) := by
    have hlogK : K ≤ Nat.log 2 (n+2) :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2)
        (le_trans hnN (Nat.le_add_right n 2))
    have hcast : ((Qf n : ℕ) : ℝ) = ((Nat.log 2 (n+2) : ℕ) : ℝ)^2 := by
      unfold Qf; push_cast; ring
    have hKle : ((K:ℝ))^2 ≤ ((Nat.log 2 (n+2) : ℕ) : ℝ)^2 := by
      have h1 : (K:ℝ) ≤ ((Nat.log 2 (n+2) : ℕ) : ℝ) := by exact_mod_cast hlogK
      exact pow_le_pow_left₀ (by positivity) h1 2
    rw [hcast]
    exact le_trans hKa hKle
  have he14a : (2000:ℝ) * (n:ℝ) / (Qf n:ℝ) ≤ (e:ℝ)/14 * (n:ℝ) := by
    have hQ0 : (0:ℝ) < (Qf n:ℝ) := by exact_mod_cast Qf_pos n
    have h14 : (0:ℝ) < 14 := by norm_num
    have hEQf : 28000 ≤ e * (Qf n:ℝ) := by
      have h1 := hQfge
      rw [div_le_iff_of_pos he] at h1
      rw [mul_comm]
      exact h1
    have hmult : 28000 * (n:ℝ) ≤ (e * (Qf n:ℝ)) * (n:ℝ) :=
      mul_le_mul_of_nonneg_right hEQf hn0r.le
    have hrew : (e * (Qf n:ℝ)) * (n:ℝ) = (e * (n:ℝ)) * (Qf n:ℝ) := by ring
    rw [hrew] at hmult
    have hgoal2 : (2000:ℝ) * (n:ℝ) * 14 = 28000 * (n:ℝ) := by ring
    rw [show (e:ℝ)/14*(n:ℝ) = (e*(n:ℝ))/14 from by ring]
    rw [div_le_div_iff₀ hQ0 h14, hgoal2]
    exact hmult
  -- (b) n^{1/6} ≥ 1.54e11/e
  have hKb : (38:ℝ) + Real.log (1/e) / Real.log 2 ≤ (K:ℝ)/6 := by
    by_cases he1 : e ≤ 1
    · have hlogle : Real.log (1/e) ≤ (1:ℝ)/e - 1 := Real.log_le_sub_one_of_pos hinv
      have hbound : Real.log (1/e) / Real.log 2 ≤ 2/e := by
        rw [div_le_div_iff₀ hln2pos he]
        have h1 : Real.log (1/e) * e ≤ 1 := by
          have h2 : Real.log (1/e) * e ≤ ((1/e:ℝ) - 1) * e :=
            mul_le_mul_of_nonneg_right hlogle he.le
          have h3 : ((1/e:ℝ) - 1) * e < 1 := by
            have h4 : (1/e:ℝ) * e = 1 := by field_simp [he.ne']
            have h5 : ((1/e:ℝ) - 1) * e < (1/e:ℝ) * e :=
              mul_lt_mul_of_pos_right (by linarith : (1/e:ℝ) - 1 < 1/e) he
            rwa [h4] at h5
          linarith
        have h3 : (1:ℝ) ≤ 2 * Real.log 2 := by linarith [log_two_gt_half]
        linarith
      calc (38:ℝ) + Real.log (1/e) / Real.log 2
          ≤ 38 + 2/e := by linarith [hbound]
        _ ≤ (K:ℝ)/6 := by
            have hK6 : (K:ℝ)/6 = 200 + (40 * ((Nat.ceil (1/e) : ℕ) : ℝ))/6 := by
              rw [hKcast, add_div]
              have h1200 : (1200:ℝ)/6 = 200 := by norm_num
              rw [h1200]
            have h2 : (2:ℝ)/e ≤ (40 * ((Nat.ceil (1/e) : ℕ) : ℝ))/6 := by
              have ha : (2:ℝ)/e ≤ 40/(6*e) := by
                rw [div_le_div_iff₀ he (by positivity : (0:ℝ) < 6*e)]
                linarith
              have hb : 40/(6*e) ≤ (40 * ((Nat.ceil (1/e) : ℕ) : ℝ))/6 := by
                have hd : 40/(6*e) = (40/6) * (1/e) := by ring
                have he2 : (40/6) * (1/e) ≤ (40/6) * ((Nat.ceil (1/e) : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hKceil (by positivity)
                have hf : (40/6) * ((Nat.ceil (1/e) : ℕ) : ℝ)
                    = (40 * ((Nat.ceil (1/e) : ℕ) : ℝ))/6 := by ring
                rw [← hd, hf] at he2
                exact he2
              linarith [ha, hb]
            have h5 : (200:ℝ) ≤ 200 + (40 * ((Nat.ceil (1/e) : ℕ) : ℝ))/6 := by linarith
            linarith [h2, h5]
    · have hlogneg : Real.log (1/e) < 0 := by
        rw [Real.log_neg_iff hinv, div_lt_one he]
        linarith
      have hK6 : (200:ℝ) ≤ (K:ℝ)/6 := by
        have h1 : (1200:ℝ) ≤ (K:ℝ) := by linarith [hKcast]
        have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 6)
        rwa [show (1200:ℝ)/6 = 200 from by norm_num] at h2
      have hdivneg : Real.log (1/e) / Real.log 2 ≤ 0 :=
        (div_neg_of_neg_of_pos hlogneg hln2pos).le
      calc (38:ℝ) + Real.log (1/e) / Real.log 2 ≤ (38:ℝ) := by linarith [hdivneg]
        _ ≤ 200 := by norm_num
        _ ≤ (K:ℝ)/6 := hK6
  have h2t : (2:ℝ)^((Real.log (1/e))/(Real.log 2)) = 1/e := by
    have hpos2 : (0:ℝ) < (2:ℝ)^((Real.log (1/e))/(Real.log 2)) :=
      Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _
    calc (2:ℝ)^((Real.log (1/e))/(Real.log 2))
        = Real.exp (Real.log ((2:ℝ)^((Real.log (1/e))/(Real.log 2)))) :=
          (Real.exp_log hpos2).symm
      _ = Real.exp (Real.log (1/e)) := by
            rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
            field_simp [hln2ne]
      _ = 1/e := Real.exp_log hinv
  have hnb : (154000000000:ℝ) / e ≤ (n:ℝ)^(1/6:ℝ) := by
    have h1 : ((2:ℝ)^K : ℝ) ≤ (n:ℝ) := by exact_mod_cast hnN
    have h2 : ((2:ℝ)^K : ℝ)^(1/6:ℝ) ≤ (n:ℝ)^(1/6:ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (2:ℝ)^((K:ℝ)/6) = ((2:ℝ)^K : ℝ)^(1/6:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    have h38 : (154000000000:ℝ) ≤ (2:ℝ)^38 := by norm_num
    have hstep1 : 154000000000 / e ≤ (2:ℝ)^38 * (1/e) := by
      have h4 := div_le_div_of_nonneg_right h38 he.le
      rwa [show (2:ℝ)^38 / e = (2:ℝ)^38 * (1/e) from by field_simp [he.ne']] at h4
    have hstep2 : (2:ℝ)^38 * (1/e) ≤ (2:ℝ)^((K:ℝ)/6) := by
      have h38r : (2:ℝ)^38 = (2:ℝ)^(38:ℝ) := (Real.rpow_natCast 2 38).symm
      rw [h38r, ← h2t, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hKb
    have hstep3 : (2:ℝ)^((K:ℝ)/6) ≤ (n:ℝ)^(1/6:ℝ) := by rw [h3]; exact h2
    exact le_trans (le_trans hstep1 hstep2) hstep3
  have he14b : (11000000000:ℝ) * (n:ℝ)^(5/6:ℝ) ≤ (e:ℝ)/14 * (n:ℝ) := by
    have h2 : e * (n:ℝ)^(1/6:ℝ) ≥ 154000000000 := by
      calc e * (n:ℝ)^(1/6:ℝ) ≥ e * (154000000000 / e) :=
            mul_le_mul_of_nonneg_left hnb he.le
        _ = 154000000000 := by field_simp [he.ne']
    have hn5 : (0:ℝ) ≤ (n:ℝ)^(5/6:ℝ) := Real.rpow_nonneg hn0r.le _
    have h4 : (n:ℝ)^(1/6:ℝ) * (n:ℝ)^(5/6:ℝ) = (n:ℝ) := by
      rw [← Real.rpow_add hn0r, show (1/6:ℝ) + (5/6:ℝ) = 1 from by norm_num, Real.rpow_one]
    have h3 : 154000000000 * (n:ℝ)^(5/6:ℝ) ≤ e * (n:ℝ) := by
      have h5 : 154000000000 * (n:ℝ)^(5/6:ℝ)
          ≤ (e * (n:ℝ)^(1/6:ℝ)) * (n:ℝ)^(5/6:ℝ) :=
        mul_le_mul_of_nonneg_right h2 hn5
      have h6 : (e * (n:ℝ)^(1/6:ℝ)) * (n:ℝ)^(5/6:ℝ) = e * (n:ℝ) := by
        have h7 : (e * (n:ℝ)^(1/6:ℝ)) * (n:ℝ)^(5/6:ℝ)
            = e * ((n:ℝ)^(1/6:ℝ) * (n:ℝ)^(5/6:ℝ)) := by ring
        rw [h7, h4]
      rw [h6] at h5
      exact h5
    have h14 : (0:ℝ) < 14 := by norm_num
    rw [show (e:ℝ)/14*(n:ℝ) = (e*(n:ℝ))/14 from by ring]
    rw [le_div_iff_of_pos h14]
    have heq : (11000000000:ℝ) * (n:ℝ)^(5/6:ℝ) * 14 = 154000000000 * (n:ℝ)^(5/6:ℝ) := by
      ring
    rw [heq]
    exact h3
  -- hlow 对所有截断 A 成立
  have hlow : ∀ A : ℕ, Qf n < A → A ≤ Q1f n →
      goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/7) * n
        ≤ ∑ q ∈ Finset.Ioc (Qf n) A, modelCoeff n q * annMassOuter n q := by
    intro A hQA hA
    have habs := modelAbs_le_const n A hn63 hA
    have hneg : -(∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q)
        ≤ ∑ q ∈ Finset.Ioc (Qf n) A, modelCoeff n q * annMassOuter n q := by
      have h1 := Finset.abs_sum_le_sum_abs
        (f := fun q => modelCoeff n q * annMassOuter n q) (Finset.Ioc (Qf n) A)
      have h2 : ∀ q ∈ Finset.Ioc (Qf n) A,
          |modelCoeff n q * annMassOuter n q| = |modelCoeff n q| * annMassOuter n q := by
        intro q hq
        have hq0 : (0:ℕ) < q := by
          have hq1 := Qf_pos n
          have hq2 := (Finset.mem_Ioc.mp hq).1
          omega
        rw [abs_mul, abs_of_nonneg (annMassOuter_nonneg n q hn63 hq0)]
      rw [Finset.sum_congr rfl h2] at h1
      exact le_trans (neg_le_neg h1) (neg_abs_le _)
    have heq7 : (e:ℝ)/7*n = (e/14)*n + (e/14)*n := by ring
    calc goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re - (e/7)*n
        ≤ 11000000000 * (n:ℝ)^(5/6:ℝ) - (e/7)*n := by linarith [diag_annInt_le n hn63]
      _ ≤ 11000000000 * (n:ℝ)^(5/6:ℝ)
            - ((2000*(n:ℝ)/(Qf n:ℝ)) + 11000000000 * (n:ℝ)^(5/6:ℝ)) := by
          rw [heq7]
          linarith [he14a, he14b]
      _ = -(2000*(n:ℝ)/(Qf n:ℝ)) := by ring
      _ ≤ -(∑ q ∈ Finset.Ioc (Qf n) A, |modelCoeff n q| * annMassOuter n q) := by
          linarith [habs]
      _ ≤ ∑ q ∈ Finset.Ioc (Qf n) A, modelCoeff n q * annMassOuter n q := by
          linarith [hneg]
  exact wideAnnulusModelFloor_of_lowFloor n hn63 he hQ hlow

end Asymptotic
