import Mathlib

/-!
# Exact crest-factor minimum for seven equal consecutive harmonics

For `u(t) = (∑_{n=1}^{7} sin(2π n t + φ_n)) / √14` this file proves the exact minimum of `max |u|` and of the crest
factor `max |u| / rms u` over all phases, and describes every minimizer (`CFM.Seven.caseA`).

Parts: A definitions and charts; B phase-cover checker, its soundness and its certificate; C estimates and rational
tables; D the contact point (Banach fixed point); E its feasibility; F local optimality; G the main theorem.
The certificate trees `tree0 … tree31` and the tables were computed by the programs in `generators/`; Lean checks
all of them with exact integer and rational arithmetic in the kernel.
-/

set_option autoImplicit false

namespace CFM.Seven

/-! ## A. The signal, its charts, and the contact system

Definitions and elementary lemmas for seven harmonics.  The gauge, chart, period, RMS and peak arguments are adapted
from the Apache-2.0 `CFM.Six` proof (six-harmonic-crest-factor-lean, `MathResearch/CFM6/Proof.lean`) by
Keaton Coletti and Pawel Kalczynski. -/

/-- The normalized signal; time is measured in periods. -/
noncomputable def unitWave (a b c d e f g t : ℝ) : ℝ :=
  (Real.sin (2 * Real.pi * t + a) + Real.sin (4 * Real.pi * t + b) +
    Real.sin (6 * Real.pi * t + c) + Real.sin (8 * Real.pi * t + d) +
    Real.sin (10 * Real.pi * t + e) + Real.sin (12 * Real.pi * t + f) +
    Real.sin (14 * Real.pi * t + g)) / Real.sqrt 14

/-- The unscaled wave in angular time, with the first phase gauged away. -/
noncomputable def wave (a b c d e f x : ℝ) : ℝ :=
  Real.sin x + Real.sin (2 * x + a) + Real.sin (3 * x + b) + Real.sin (4 * x + c) +
    Real.sin (5 * x + d) + Real.sin (6 * x + e) + Real.sin (7 * x + f)

/-- The time derivative of `wave`. -/
noncomputable def slope (a b c d e f x : ℝ) : ℝ :=
  Real.cos x + 2 * Real.cos (2 * x + a) + 3 * Real.cos (3 * x + b) + 4 * Real.cos (4 * x + c) +
    5 * Real.cos (5 * x + d) + 6 * Real.cos (6 * x + e) + 7 * Real.cos (7 * x + f)

def HasPeakAtMost (a b c d e f g s : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, |unitWave a b c d e f g t| ≤ s

theorem unitWave_gauge (a b c d e f g t : ℝ) :
    unitWave a b c d e f g t =
      wave (b - 2 * a) (c - 3 * a) (d - 4 * a) (e - 5 * a) (f - 6 * a) (g - 7 * a)
        (2 * Real.pi * t + a) / Real.sqrt 14 := by
  unfold unitWave wave
  rw [show 2 * (2 * Real.pi * t + a) + (b - 2 * a) = 4 * Real.pi * t + b by ring,
    show 3 * (2 * Real.pi * t + a) + (c - 3 * a) = 6 * Real.pi * t + c by ring,
    show 4 * (2 * Real.pi * t + a) + (d - 4 * a) = 8 * Real.pi * t + d by ring,
    show 5 * (2 * Real.pi * t + a) + (e - 5 * a) = 10 * Real.pi * t + e by ring,
    show 6 * (2 * Real.pi * t + a) + (f - 6 * a) = 12 * Real.pi * t + f by ring,
    show 7 * (2 * Real.pi * t + a) + (g - 7 * a) = 14 * Real.pi * t + g by ring]

noncomputable def chartCos (z : ℝ) : ℝ := (1 - z ^ 2) / (1 + z ^ 2)
noncomputable def chartSin (z : ℝ) : ℝ := 2 * z / (1 + z ^ 2)

theorem chart_circle (z : ℝ) : chartCos z ^ 2 + chartSin z ^ 2 = 1 := by
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  unfold chartCos chartSin
  field_simp [hd]
  ring

theorem chart_inverse (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (hu : u ≠ -1) :
    chartCos (v / (1 + u)) = u ∧ chartSin (v / (1 + u)) = v := by
  have hd : 1 + u ≠ 0 := by
    intro hz
    apply hu
    linarith
  have hs : (1 + u) ^ 2 + v ^ 2 = 2 * (1 + u) := by nlinarith
  have hn : 1 + (v / (1 + u)) ^ 2 ≠ 0 := by positivity
  constructor
  · unfold chartCos
    apply (div_eq_iff hn).2
    field_simp [hd]
    have hm := congrArg (fun w : ℝ => u * w) hs
    nlinarith
  · unfold chartSin
    apply (div_eq_iff hn).2
    field_simp [hd]
    have hm := congrArg (fun w : ℝ => v * w) hs
    nlinarith

/-- `(cos (n x), sin (n x))` scaled by `d ^ n`, by complex multiplication, over any ring. -/
def harmonic {K : Type*} [Ring K] (u v : K) : ℕ → K × K
  | 0 => (1, 0)
  | n + 1 =>
    let previous := harmonic u v n
    (u * previous.1 - v * previous.2, v * previous.1 + u * previous.2)

theorem harmonic_trig (x : ℝ) (n : ℕ) :
    harmonic (Real.cos x) (Real.sin x) n = (Real.cos ((n : ℝ) * x), Real.sin ((n : ℝ) * x)) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    simp only [harmonic, ih, Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
    apply Prod.ext <;> dsimp only <;> ring

theorem harmonic_scale (d u v : ℝ) (n : ℕ) :
    harmonic (d * u) (d * v) n = (d ^ n * (harmonic u v n).1, d ^ n * (harmonic u v n).2) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    simp only [harmonic, ih, pow_succ]
    apply Prod.ext <;> dsimp only <;> ring

theorem harmonic_coords (d u v x : ℝ) (hc : u = d * Real.cos x) (hs : v = d * Real.sin x)
    (n : ℕ) :
    harmonic u v n = (d ^ n * Real.cos ((n : ℝ) * x), d ^ n * Real.sin ((n : ℝ) * x)) := by
  rw [hc, hs, harmonic_scale, harmonic_trig]

noncomputable def modeTerm (den u v c s : ℝ) (n : ℕ) : ℝ :=
  let coords := harmonic u v n
  (c * coords.2 + s * coords.1) * den ^ (7 - n)

noncomputable def waveNumerator (den u v c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ : ℝ) : ℝ :=
  modeTerm den u v 1 0 1 + modeTerm den u v c₂ s₂ 2 + modeTerm den u v c₃ s₃ 3 +
    modeTerm den u v c₄ s₄ 4 + modeTerm den u v c₅ s₅ 5 + modeTerm den u v c₆ s₆ 6 +
    modeTerm den u v c₇ s₇ 7

theorem wave_numerator (den u v a b c d e f x : ℝ)
    (hc : u = den * Real.cos x) (hs : v = den * Real.sin x) :
    waveNumerator den u v (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b)
      (Real.cos c) (Real.sin c) (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e)
      (Real.cos f) (Real.sin f) = den ^ 7 * wave a b c d e f x := by
  norm_num [waveNumerator, modeTerm, harmonic_coords den u v x hc hs, wave, Real.sin_add]
  ring

noncomputable def derivativeMode (den u v c s : ℝ) (n : ℕ) : ℝ :=
  let coords := harmonic u v n
  (n : ℝ) * (c * coords.1 - s * coords.2) * den ^ (7 - n)

noncomputable def derivativeNumerator (den u v c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ : ℝ) : ℝ :=
  derivativeMode den u v 1 0 1 + derivativeMode den u v c₂ s₂ 2 +
    derivativeMode den u v c₃ s₃ 3 + derivativeMode den u v c₄ s₄ 4 +
    derivativeMode den u v c₅ s₅ 5 + derivativeMode den u v c₆ s₆ 6 +
    derivativeMode den u v c₇ s₇ 7

theorem derivative_numerator (den u v a b c d e f x : ℝ)
    (hc : u = den * Real.cos x) (hs : v = den * Real.sin x) :
    derivativeNumerator den u v (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b)
      (Real.cos c) (Real.sin c) (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e)
      (Real.cos f) (Real.sin f) = den ^ 7 * slope a b c d e f x := by
  norm_num [derivativeNumerator, derivativeMode, harmonic_coords den u v x hc hs, slope, Real.cos_add]
  ring

noncomputable def D (z : ℝ) : ℝ := 1 + z ^ 2
noncomputable def U (z : ℝ) : ℝ := 1 - z ^ 2
noncomputable def V (z : ℝ) : ℝ := 2 * z

/-- Wave numerator in the primary chart `x = 2 arctan z`. -/
noncomputable def Q (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ z : ℝ) : ℝ :=
  waveNumerator (D z) (U z) (V z) c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇

/-- Wave numerator in the reciprocal chart `x = π - 2 arctan w`. -/
noncomputable def Qr (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ w : ℝ) : ℝ :=
  waveNumerator (D w) (-U w) (V w) c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇

noncomputable def R (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ z : ℝ) : ℝ :=
  derivativeNumerator (D z) (U z) (V z) c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇

noncomputable def Rr (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ w : ℝ) : ℝ :=
  derivativeNumerator (D w) (-U w) (V w) c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇

theorem D_pos (z : ℝ) : 0 < D z := by unfold D; positivity

theorem circle_phases (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ a : ℝ, Real.cos a = c ∧ Real.sin a = s := by
  have hc := Real.cos_arccos (show -1 ≤ c by nlinarith [sq_nonneg (c + 1), sq_nonneg s])
    (show c ≤ 1 by nlinarith [sq_nonneg (c - 1), sq_nonneg s])
  have hs : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hp : 0 ≤ s
  · exact ⟨Real.arccos c, hc, hs.trans (abs_of_nonneg hp)⟩
  · refine ⟨-Real.arccos c, by simpa only [Real.cos_neg] using hc, ?_⟩
    rw [Real.sin_neg, hs, abs_of_neg (lt_of_not_ge hp), neg_neg]

theorem U_eq (z : ℝ) : U z = D z * chartCos z := by
  unfold U D chartCos
  field_simp

theorem V_eq (z : ℝ) : V z = D z * chartSin z := by
  unfold V D chartSin
  field_simp

theorem wave_chart (a b c d e f x z : ℝ) (hc : Real.cos x = chartCos z)
    (hs : Real.sin x = chartSin z) :
    Q (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
      (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e) (Real.cos f) (Real.sin f) z =
      D z ^ 7 * wave a b c d e f x :=
  wave_numerator _ _ _ _ _ _ _ _ _ _ (by rw [hc, U_eq]) (by rw [hs, V_eq])

theorem wave_chart_reciprocal (a b c d e f x w : ℝ) (hc : Real.cos x = -chartCos w)
    (hs : Real.sin x = chartSin w) :
    Qr (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
      (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e) (Real.cos f) (Real.sin f) w =
      D w ^ 7 * wave a b c d e f x :=
  wave_numerator _ _ _ _ _ _ _ _ _ _ (by rw [hc, U_eq, mul_neg]) (by rw [hs, V_eq])

theorem slope_chart (a b c d e f x z : ℝ) (hc : Real.cos x = chartCos z)
    (hs : Real.sin x = chartSin z) :
    R (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
      (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e) (Real.cos f) (Real.sin f) z =
      D z ^ 7 * slope a b c d e f x :=
  derivative_numerator _ _ _ _ _ _ _ _ _ _ (by rw [hc, U_eq]) (by rw [hs, V_eq])

theorem slope_chart_reciprocal (a b c d e f x w : ℝ) (hc : Real.cos x = -chartCos w)
    (hs : Real.sin x = chartSin w) :
    Rr (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
      (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e) (Real.cos f) (Real.sin f) w =
      D w ^ 7 * slope a b c d e f x :=
  derivative_numerator _ _ _ _ _ _ _ _ _ _ (by rw [hc, U_eq, mul_neg]) (by rw [hs, V_eq])

theorem wave_chart_excluded (a b c d e f x : ℝ) (hc : Real.cos x = -1) :
    wave a b c d e f x =
      Real.sin a - Real.sin b + Real.sin c - Real.sin d + Real.sin e - Real.sin f := by
  have hs : Real.sin x = 0 := by nlinarith [Real.sin_sq_add_cos_sq x]
  have h := wave_numerator 1 (-1) 0 a b c d e f x
    (by simpa only [one_mul] using hc.symm) (by simpa only [one_mul] using hs.symm)
  norm_num [waveNumerator, modeTerm, harmonic] at h
  linarith

def PhaseCircles (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ : ℝ) : Prop :=
  c₂ ^ 2 + s₂ ^ 2 = 1 ∧ c₃ ^ 2 + s₃ ^ 2 = 1 ∧ c₄ ^ 2 + s₄ ^ 2 = 1 ∧ c₅ ^ 2 + s₅ ^ 2 = 1 ∧
    c₆ ^ 2 + s₆ ^ 2 = 1 ∧ c₇ ^ 2 + s₇ ^ 2 = 1

/-- The unscaled wave with these relative phases never exceeds `m` in absolute value.  The value at
`x = π`, which the primary chart misses, is listed separately. -/
def Feasible (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m : ℝ) : Prop :=
  PhaseCircles c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ ∧ 0 ≤ m ∧
    |s₂ - s₃ + s₄ - s₅ + s₆ - s₇| ≤ m ∧
    ∀ z : ℝ, 0 ≤ m * D z ^ 7 - Q c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ z ∧
      0 ≤ m * D z ^ 7 + Q c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ z

theorem cos_sin_circle (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  rw [add_comm, Real.sin_sq_add_cos_sq]

theorem feasible_iff_angular (a b c d e f m : ℝ) :
    Feasible (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
      (Real.cos d) (Real.sin d) (Real.cos e) (Real.sin e) (Real.cos f) (Real.sin f) m ↔
      ∀ x : ℝ, |wave a b c d e f x| ≤ m := by
  constructor
  · rintro ⟨_, _, hinf, h⟩ x
    by_cases hx : Real.cos x = -1
    · rwa [wave_chart_excluded a b c d e f x hx]
    · obtain ⟨hc, hs⟩ := chart_inverse _ _ (cos_sin_circle x) hx
      let z := Real.sin x / (1 + Real.cos x)
      have he := wave_chart a b c d e f x z hc.symm hs.symm
      obtain ⟨hu, hl⟩ := h z
      rw [he] at hu hl
      have hd := pow_pos (D_pos z) 7
      rw [abs_le]
      exact ⟨le_of_mul_le_mul_left (by linarith) hd, le_of_mul_le_mul_left (by linarith) hd⟩
  · intro h
    refine ⟨⟨cos_sin_circle a, cos_sin_circle b, cos_sin_circle c, cos_sin_circle d,
      cos_sin_circle e, cos_sin_circle f⟩, (abs_nonneg _).trans (h 0), ?_, ?_⟩
    · simpa only [wave_chart_excluded a b c d e f Real.pi Real.cos_pi] using h Real.pi
    · intro z
      obtain ⟨x, hc, hs⟩ := circle_phases _ _ (chart_circle z)
      rw [wave_chart a b c d e f x z hc hs]
      obtain ⟨hl, hu⟩ := abs_le.mp (h x)
      have hd := (pow_pos (D_pos z) 7).le
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hu hd],
        by linarith [mul_le_mul_of_nonneg_left hl hd]⟩

theorem unitWave_add_int (a b c d e f g t : ℝ) (n : ℤ) :
    unitWave a b c d e f g (t + (n : ℝ)) = unitWave a b c d e f g t := by
  unfold unitWave
  rw [show 2 * Real.pi * (t + (n : ℝ)) + a =
        (2 * Real.pi * t + a) + (n : ℝ) * (2 * Real.pi) by ring,
      show 4 * Real.pi * (t + (n : ℝ)) + b =
        (4 * Real.pi * t + b) + ((2 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 6 * Real.pi * (t + (n : ℝ)) + c =
        (6 * Real.pi * t + c) + ((3 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 8 * Real.pi * (t + (n : ℝ)) + d =
        (8 * Real.pi * t + d) + ((4 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 10 * Real.pi * (t + (n : ℝ)) + e =
        (10 * Real.pi * t + e) + ((5 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 12 * Real.pi * (t + (n : ℝ)) + f =
        (12 * Real.pi * t + f) + ((6 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show 14 * Real.pi * (t + (n : ℝ)) + g =
        (14 * Real.pi * t + g) + ((7 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

theorem angular_wave_in_period (a b c d e f g x : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      unitWave a b c d e f g t =
        wave (b - 2 * a) (c - 3 * a) (d - 4 * a) (e - 5 * a) (f - 6 * a) (g - 7 * a) x /
          Real.sqrt 14 := by
  let s := (x - a) / (2 * Real.pi)
  let n : ℤ := ⌊s⌋
  let t := s - (n : ℝ)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Int.floor_le s)
  have ht₁ : t ≤ 1 := by
    exact sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one s])
  have hxs : 2 * Real.pi * s + a = x := by
    dsimp [s]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨t, ⟨ht₀, ht₁⟩, ?_⟩
  rw [← unitWave_add_int a b c d e f g t n, show t + (n : ℝ) = s from sub_add_cancel _ _,
    unitWave_gauge, hxs]

theorem feasible_iff_period (a b c d e f g m : ℝ) :
    Feasible (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a))
      (Real.cos (c - 3 * a)) (Real.sin (c - 3 * a))
      (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
      (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a))
      (Real.cos (f - 6 * a)) (Real.sin (f - 6 * a))
      (Real.cos (g - 7 * a)) (Real.sin (g - 7 * a)) m ↔
      HasPeakAtMost a b c d e f g (m / Real.sqrt 14) := by
  rw [feasible_iff_angular]
  have hp : 0 < Real.sqrt 14 := by positivity
  unfold HasPeakAtMost
  constructor
  · intro h t _
    rw [unitWave_gauge, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    exact h _
  · intro h x
    obtain ⟨t, ht, he⟩ := angular_wave_in_period a b c d e f g x
    specialize h t ht
    rwa [he, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp] at h

/-- Maximum absolute value of the signal on its closed unit period. -/
noncomputable def peak (a b c d e f g : ℝ) : ℝ :=
  sSup ((fun t => |unitWave a b c d e f g t|) '' Set.Icc 0 1)

theorem peak_isGreatest (a b c d e f g : ℝ) :
    IsGreatest ((fun t => |unitWave a b c d e f g t|) '' Set.Icc 0 1) (peak a b c d e f g) := by
  have hc : Continuous (fun t => |unitWave a b c d e f g t|) := by unfold unitWave; fun_prop
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, zero_le_one⟩ hc.continuousOn
  have hg : IsGreatest ((fun t => |unitWave a b c d e f g t|) '' Set.Icc 0 1)
      |unitWave a b c d e f g t| := by
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hm hu
  have heq : peak a b c d e f g = |unitWave a b c d e f g t| := hg.csSup_eq
  rwa [heq]

theorem peak_attains (a b c d e f g : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, |unitWave a b c d e f g t| = peak a b c d e f g :=
  (peak_isGreatest a b c d e f g).1

theorem peak_le_iff (a b c d e f g t : ℝ) :
    peak a b c d e f g ≤ t ↔ HasPeakAtMost a b c d e f g t := by
  constructor
  · intro h u hu
    exact ((peak_isGreatest a b c d e f g).2 ⟨u, hu, rfl⟩).trans h
  · intro h
    obtain ⟨u, hu, he⟩ := peak_attains a b c d e f g
    rw [← he]
    exact h u hu

/-- Root mean square over one unit period. -/
noncomputable def rms (a b c d e f g : ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..1, unitWave a b c d e f g t ^ 2)

/-- Conventional crest factor. -/
noncomputable def crestFactor (a b c d e f g : ℝ) : ℝ := peak a b c d e f g / rms a b c d e f g

noncomputable def cosMode (n : ℤ) (c t : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * (2 * Real.pi) * t + c)

theorem integral_cos_mode (n : ℤ) (hn : n ≠ 0) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, cosMode n c t) = 0 := by
  unfold cosMode
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_add Real.cos
    (mul_ne_zero hn' (by positivity)) c, integral_cos, mul_zero, zero_add, mul_one,
    add_comm ((n : ℝ) * (2 * Real.pi)) c, Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

noncomputable def sinMode (n : ℤ) (c t : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * (2 * Real.pi) * t + c)

theorem integral_sin_product (n k : ℤ) (hn : 0 < n) (hk : 0 < k) (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, sinMode n a t * sinMode k b t) =
      if n = k then Real.cos (a - b) / 2 else 0 := by
  have hprod (t : ℝ) : sinMode n a t * sinMode k b t =
      (cosMode (n-k) (a-b) t - cosMode (n+k) (a+b) t) / 2 := by
    unfold sinMode cosMode
    push_cast
    have h := Real.two_mul_sin_mul_sin ((n : ℝ) * (2 * Real.pi) * t + a)
      ((k : ℝ) * (2 * Real.pi) * t + b)
    rw [show (n : ℝ) * (2 * Real.pi) * t + a - ((k : ℝ) * (2 * Real.pi) * t + b) =
      ((n : ℝ) - k) * (2 * Real.pi) * t + (a-b) by ring,
      show (n : ℝ) * (2 * Real.pi) * t + a + ((k : ℝ) * (2 * Real.pi) * t + b) =
      ((n : ℝ) + k) * (2 * Real.pi) * t + (a+b) by ring] at h
    linarith only [h]
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
    integral_cos_mode (n+k) (by omega)]
  · by_cases h : n = k
    · subst k
      simp [cosMode, intervalIntegral.integral_const]
    · rw [ite_eq_right (by exact h), integral_cos_mode (n-k) (by omega)]
      ring
  all_goals
    apply Continuous.intervalIntegrable
    unfold cosMode
    fun_prop

theorem meanSquare_eq (a b c d e f g : ℝ) :
    (∫ t in (0 : ℝ)..1, unitWave a b c d e f g t ^ 2) = 1 / 4 := by
  let phase : Fin 7 → ℝ := ![a,b,c,d,e,f,g]
  let freq (i : Fin 7) : ℤ := (i.val : ℤ) + 1
  let signal (i : Fin 7) (t : ℝ) := sinMode (freq i) (phase i) t
  have hunit (t : ℝ) : unitWave a b c d e f g t = (∑ i, signal i t) / Real.sqrt 14 := by
    simp only [Fin.sum_univ_succ, unitWave, signal, freq, phase, sinMode, Matrix.cons_val]
    norm_num
    ring_nf
  simp_rw [hunit, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (14 : ℝ)), pow_two,
    Finset.sum_mul_sum]
  rw [intervalIntegral.integral_div]
  have hcont (i : Fin 7) : Continuous (signal i) := by unfold signal sinMode; fun_prop
  have hprod (i j : Fin 7) :
      IntervalIntegrable (fun t => signal i t * signal j t) MeasureTheory.volume 0 1 :=
    ((hcont i).mul (hcont j)).intervalIntegrable ..
  have hsum (i : Fin 7) :
      IntervalIntegrable (fun t => ∑ j, signal i t * signal j t) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun j _ => (hcont i).mul (hcont j))
  rw [intervalIntegral.integral_finsetSum (fun i _ => hsum i)]
  have hrow (i : Fin 7) : (∫ t in (0 : ℝ)..1, ∑ j, signal i t * signal j t) =
      ∑ j, ∫ t in (0 : ℝ)..1, signal i t * signal j t :=
    intervalIntegral.integral_finsetSum (fun j _ => hprod i j)
  simp_rw [hrow]
  have horth (i j : Fin 7) :
      (∫ t in (0 : ℝ)..1, signal i t * signal j t) = if i = j then (1/2 : ℝ) else 0 := by
    have hp (k : Fin 7) : 0 < freq k := by dsimp [freq]; omega
    change (∫ t in (0 : ℝ)..1, sinMode (freq i) (phase i) t * sinMode (freq j) (phase j) t) = _
    rw [integral_sin_product _ _ (hp i) (hp j)]
    by_cases hij : i = j
    · subst j
      simp
    · have hne : freq i ≠ freq j := by
        intro he
        apply hij
        apply Fin.ext
        dsimp [freq] at he
        omega
      simp [hij, hne]
  simp_rw [horth]
  norm_num

theorem rms_eq (a b c d e f g : ℝ) : rms a b c d e f g = 1 / 2 := by
  rw [rms, meanSquare_eq, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The minimum absolute peak over the original seven-phase space. -/
noncomputable def optimalPeak : ℝ :=
  sInf {v | ∃ a b c d e f g : ℝ, peak a b c d e f g = v}

/-- The minimum conventional crest factor over the original seven-phase space. -/
noncomputable def optimalCrestFactor : ℝ :=
  sInf {v | ∃ a b c d e f g : ℝ, crestFactor a b c d e f g = v}

theorem crestFactor_eq (a b c d e f g : ℝ) :
    crestFactor a b c d e f g = 2 * peak a b c d e f g := by
  rw [crestFactor, rms_eq]
  ring

theorem angular_reflect (a b c d e f x : ℝ) :
    wave (-a) (-b) (-c) (-d) (-e) (-f) (-x) = -wave a b c d e f x := by
  unfold wave
  rw [show 2 * -x + -a = -(2*x+a) by ring, show 3 * -x + -b = -(3*x+b) by ring,
    show 4 * -x + -c = -(4*x+c) by ring, show 5 * -x + -d = -(5*x+d) by ring,
    show 6 * -x + -e = -(6*x+e) by ring, show 7 * -x + -f = -(7*x+f) by ring]
  simp only [Real.sin_neg]
  ring

theorem angular_shift (a b c d e f x : ℝ) :
    wave (a+Real.pi) b (c+Real.pi) d (e+Real.pi) f (x+Real.pi) = -wave a b c d e f x := by
  unfold wave
  rw [show 2*(x+Real.pi)+(a+Real.pi) = ((2*x+a)+2*Real.pi)+Real.pi by ring,
    show 3*(x+Real.pi)+b = ((3*x+b)+2*Real.pi)+Real.pi by ring,
    show 4*(x+Real.pi)+(c+Real.pi) = (((4*x+c)+2*Real.pi)+2*Real.pi)+Real.pi by ring,
    show 5*(x+Real.pi)+d = (((5*x+d)+2*Real.pi)+2*Real.pi)+Real.pi by ring,
    show 6*(x+Real.pi)+(e+Real.pi) =
      ((((6*x+e)+2*Real.pi)+2*Real.pi)+2*Real.pi)+Real.pi by ring,
    show 7*(x+Real.pi)+f = ((((7*x+f)+2*Real.pi)+2*Real.pi)+2*Real.pi)+Real.pi by ring]
  simp only [Real.sin_add_pi, Real.sin_add_two_pi]
  ring

theorem feasible_reflect {c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m : ℝ}
    (h : Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m) :
    Feasible c₂ (-s₂) c₃ (-s₃) c₄ (-s₄) c₅ (-s₅) c₆ (-s₆) c₇ (-s₇) m := by
  obtain ⟨a,rfl,rfl⟩ := circle_phases _ _ h.1.1
  obtain ⟨b,rfl,rfl⟩ := circle_phases _ _ h.1.2.1
  obtain ⟨c,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.1
  obtain ⟨d,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.2.1
  obtain ⟨e,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.2.2.1
  obtain ⟨f,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.2.2.2
  rw [← Real.cos_neg a, ← Real.sin_neg a, ← Real.cos_neg b, ← Real.sin_neg b,
    ← Real.cos_neg c, ← Real.sin_neg c, ← Real.cos_neg d, ← Real.sin_neg d,
    ← Real.cos_neg e, ← Real.sin_neg e, ← Real.cos_neg f, ← Real.sin_neg f, feasible_iff_angular]
  intro x
  have hx := (feasible_iff_angular ..).mp h (-x)
  rw [← abs_neg (wave a b c d e f (-x)), ← angular_reflect, neg_neg] at hx
  exact hx

theorem feasible_shift {c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m : ℝ}
    (h : Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m) :
    Feasible (-c₂) (-s₂) c₃ s₃ (-c₄) (-s₄) c₅ s₅ (-c₆) (-s₆) c₇ s₇ m := by
  obtain ⟨a,rfl,rfl⟩ := circle_phases _ _ h.1.1
  obtain ⟨b,rfl,rfl⟩ := circle_phases _ _ h.1.2.1
  obtain ⟨c,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.1
  obtain ⟨d,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.2.1
  obtain ⟨e,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.2.2.1
  obtain ⟨f,rfl,rfl⟩ := circle_phases _ _ h.1.2.2.2.2.2
  rw [← Real.cos_add_pi, ← Real.sin_add_pi, ← Real.cos_add_pi, ← Real.sin_add_pi,
    ← Real.cos_add_pi, ← Real.sin_add_pi, feasible_iff_angular]
  intro x
  have hx := (feasible_iff_angular ..).mp h (x-Real.pi)
  rw [← abs_neg (wave a b c d e f (x-Real.pi)), ← angular_shift, sub_add_cancel] at hx
  exact hx

theorem feasible_transform {c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m ε η : ℝ}
    (hε : ε = -1 ∨ ε = 1) (hη : η = -1 ∨ η = 1)
    (h : Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m) :
    Feasible (ε*c₂) (ε*η*s₂) c₃ (η*s₃) (ε*c₄) (ε*η*s₄) c₅ (η*s₅) (ε*c₆) (ε*η*s₆) c₇ (η*s₇) m := by
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
  · simpa using feasible_shift (feasible_reflect h)
  · simpa using feasible_shift h
  · simpa using feasible_reflect h
  · simpa using h

/-! ## B. Phase cover: weighted time witnesses on dyadic half-angle boxes

Relative phase `j` is described by `t ∈ [-1,1]` with `(cos, sin) = (±(1-t²)/(1+t²), 2t/(1+t²))`.  A leaf of the
subdivision tree lists times `x_k` with integer weights.  If the wave were bounded by `tau` everywhere, the weighted
sum of its signed values at the `x_k` would be at most `tau` times the total weight.  That sum is linear in the
phase coordinates, so its minimum over a box of arcs is bounded below by its values at three rational points per arc.
A leaf passes when this lower bound already exceeds `tau` times the total weight.  All arithmetic is exact. -/

namespace Cover

/-- The interval `[l / 2^e, u / 2^e]`. -/
structure Arc where
  l : Int
  u : Int
  e : Nat

structure Box where
  a : Arc
  b : Arc
  c : Arc
  d : Arc
  e : Arc
  f : Arc

/-- Which of the modes 3, …, 7 have a negative cosine (mode 2 is reduced to the first quadrant). -/
structure Signs where
  n3 : Bool
  n4 : Bool
  n5 : Bool
  n6 : Bool
  n7 : Bool
  deriving DecidableEq

/-- A linear form in the phase coordinates: `s1 + ∑ (sj * cos θj + cj * sin θj)`, with total weight `w`. -/
structure Form where
  s1 : Int
  s2 : Int
  c2 : Int
  s3 : Int
  c3 : Int
  s4 : Int
  c4 : Int
  s5 : Int
  c5 : Int
  s6 : Int
  c6 : Int
  s7 : Int
  c7 : Int
  w : Int

def Form.add (F G : Form) : Form :=
  ⟨F.s1 + G.s1, F.s2 + G.s2, F.c2 + G.c2, F.s3 + G.s3, F.c3 + G.c3, F.s4 + G.s4, F.c4 + G.c4,
    F.s5 + G.s5, F.c5 + G.c5, F.s6 + G.s6, F.c6 + G.c6, F.s7 + G.s7, F.c7 + G.c7, F.w + G.w⟩

/-- `s * d^7 *` (wave at the time with cosine `u/d` and sine `v/d`), as a form of weight `w * d^7`. -/
def row (s w u v d : Int) : Form :=
  let c2 := u * u - v * v
  let s2 := v * u + u * v
  let c3 := u * c2 - v * s2
  let s3 := v * c2 + u * s2
  let c4 := u * c3 - v * s3
  let s4 := v * c3 + u * s3
  let c5 := u * c4 - v * s4
  let s5 := v * c4 + u * s4
  let c6 := u * c5 - v * s5
  let s6 := v * c5 + u * s5
  let c7 := u * c6 - v * s6
  let s7 := v * c6 + u * s6
  let e1 := s * d
  let e2 := e1 * d
  let e3 := e2 * d
  let e4 := e3 * d
  let e5 := e4 * d
  let d2 := d * d
  let d4 := d2 * d2
  ⟨v * (e5 * d), s2 * e5, c2 * e5, s3 * e4, c3 * e4, s4 * e3, c4 * e3, s5 * e2, c5 * e2,
    s6 * e1, c6 * e1, s7 * s, c7 * s, w * (d4 * d2 * d)⟩

/-- Unpack a witness: weight (36 bits), `|n|` (17 bits), sign of `n`, sign of the wave, chart. The time has
half-angle tangent `n / 2^16` in the primary or the reciprocal chart. -/
def witness (k : Nat) : Form :=
  let w : Int := (k % 68719476736 : Nat)
  let k1 := k / 68719476736
  let m : Int := (k1 % 131072 : Nat)
  let k2 := k1 / 131072
  let n : Int := bif k2 % 2 == 1 then -m else m
  let s : Int := bif k2 / 2 % 2 == 1 then -w else w
  let u : Int := 4294967296 - n * n
  row s w (bif k2 / 4 == 1 then -u else u) (131072 * n) (4294967296 + n * n)

def total : List Nat → Form
  | [] => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | k :: ks => (witness k).add (total ks)

/-- Lower bound (rounded down) for `A cos + B sin` on an arc, from its two ends and the crossing of its end tangents. -/
def arcLB (A B : Int) (r : Arc) : Int :=
  let E : Int := (2 ^ r.e : Nat)
  let EE := E * E
  min ((A * (EE - r.l * r.l) + B * (2 * r.l * E)) / (EE + r.l * r.l))
    (min ((A * (EE - r.l * r.u) + B * ((r.l + r.u) * E)) / (EE + r.l * r.u))
      ((A * (EE - r.u * r.u) + B * (2 * r.u * E)) / (EE + r.u * r.u)))

def arcOK (r : Arc) : Bool :=
  let E : Int := (2 ^ r.e : Nat)
  decide (0 < E * E + r.l * r.u)

def flip (n : Bool) (A : Int) : Int := bif n then -A else A

/-- `tau = tauP / tauQ = 2.6394062`, slightly above the optimum. -/
def tauP : Int := 13197031
def tauQ : Int := 5000000

def leafOK (g : Signs) (B : Box) (F : Form) : Bool :=
  arcOK B.a && arcOK B.b && arcOK B.c && arcOK B.d && arcOK B.e && arcOK B.f &&
    decide (tauP * F.w < tauQ * (F.s1 + arcLB F.s2 F.c2 B.a + arcLB (flip g.n3 F.s3) F.c3 B.b +
      arcLB (flip g.n4 F.s4) F.c4 B.c + arcLB (flip g.n5 F.s5) F.c5 B.d +
      arcLB (flip g.n6 F.s6) F.c6 B.e + arcLB (flip g.n7 F.s7) F.c7 B.f))

/-- `[lo / 2^24, hi / 2^24]` contains the arc. -/
def arcIn (lo hi : Int) (r : Arc) : Bool :=
  let E : Int := (2 ^ r.e : Nat)
  decide (lo * E ≤ r.l * 16777216) && decide (r.u * 16777216 ≤ hi * E)

def starSigns : Signs := ⟨true, true, true, true, true⟩

inductive Tree where
  | w (ks : List Nat)
  | x
  | s (j : Nat) (lo hi : Tree)

def Arc.lo (r : Arc) : Arc := ⟨2 * r.l, r.l + r.u, r.e + 1⟩
def Arc.hi (r : Arc) : Arc := ⟨r.l + r.u, 2 * r.u, r.e + 1⟩

def Box.lo (B : Box) : Nat → Box
  | 0 => { B with a := B.a.lo }
  | 1 => { B with b := B.b.lo }
  | 2 => { B with c := B.c.lo }
  | 3 => { B with d := B.d.lo }
  | 4 => { B with e := B.e.lo }
  | _ => { B with f := B.f.lo }

def Box.hi (B : Box) : Nat → Box
  | 0 => { B with a := B.a.hi }
  | 1 => { B with b := B.b.hi }
  | 2 => { B with c := B.c.hi }
  | 3 => { B with d := B.d.hi }
  | 4 => { B with e := B.e.hi }
  | _ => { B with f := B.f.hi }

def localOK (g : Signs) (B : Box) : Bool :=
  decide (g = starSigns) &&
    arcIn 2513157 2529936 B.a && arcIn (-370275) (-353497) B.b && arcIn (-7862788) (-7846009) B.c &&
    arcIn 8255369 8272147 B.d && arcIn (-11345149) (-11328370) B.e && arcIn (-897781) (-881003) B.f

def check (g : Signs) (B : Box) : Tree → Bool
  | .w ks => leafOK g B (total ks)
  | .x => localOK g B
  | .s j lo hi => check g (B.lo j) lo && check g (B.hi j) hi

/-- Mode 2 in the first quadrant, the other modes in a closed half circle. -/
def start : Box := ⟨⟨0, 1, 0⟩, ⟨-1, 1, 0⟩, ⟨-1, 1, 0⟩, ⟨-1, 1, 0⟩, ⟨-1, 1, 0⟩, ⟨-1, 1, 0⟩⟩

/-! ### Soundness -/

def Arc.Has (r : Arc) (t : ℝ) : Prop := (r.l : ℝ) / 2 ^ r.e ≤ t ∧ t ≤ (r.u : ℝ) / 2 ^ r.e

def Box.Has (B : Box) (t2 t3 t4 t5 t6 t7 : ℝ) : Prop :=
  B.a.Has t2 ∧ B.b.Has t3 ∧ B.c.Has t4 ∧ B.d.Has t5 ∧ B.e.Has t6 ∧ B.f.Has t7

noncomputable def cosOf (n : Bool) (t : ℝ) : ℝ := if n then -chartCos t else chartCos t

/-- The phases `a … f` have the half-angle coordinates `t2 … t7` in the sign chart `g`. -/
def At (g : Signs) (t2 t3 t4 t5 t6 t7 a b c d e f : ℝ) : Prop :=
  (Real.cos a = chartCos t2 ∧ Real.sin a = chartSin t2) ∧
  (Real.cos b = cosOf g.n3 t3 ∧ Real.sin b = chartSin t3) ∧
  (Real.cos c = cosOf g.n4 t4 ∧ Real.sin c = chartSin t4) ∧
  (Real.cos d = cosOf g.n5 t5 ∧ Real.sin d = chartSin t5) ∧
  (Real.cos e = cosOf g.n6 t6 ∧ Real.sin e = chartSin t6) ∧
  (Real.cos f = cosOf g.n7 t7 ∧ Real.sin f = chartSin t7)

noncomputable def tau : ℝ := 13197031 / 5000000

def Near (lo hi : Int) (t : ℝ) : Prop := (lo : ℝ) / 16777216 ≤ t ∧ t ≤ (hi : ℝ) / 16777216

def InLocal (t2 t3 t4 t5 t6 t7 : ℝ) : Prop :=
  Near 2513157 2529936 t2 ∧ Near (-370275) (-353497) t3 ∧ Near (-7862788) (-7846009) t4 ∧ Near 8255369 8272147 t5 ∧ Near (-11345149) (-11328370) t6 ∧ Near (-897781) (-881003) t7

/-- Every phase vector of the box with peak at most `tau` lies in the local box. -/
def Covered (g : Signs) (B : Box) : Prop :=
  ∀ t2 t3 t4 t5 t6 t7 a b c d e f : ℝ, B.Has t2 t3 t4 t5 t6 t7 → At g t2 t3 t4 t5 t6 t7 a b c d e f →
    (∀ x, |wave a b c d e f x| ≤ tau) → g = starSigns ∧ InLocal t2 t3 t4 t5 t6 t7

noncomputable def Form.eval (F : Form) (a b c d e f : ℝ) : ℝ :=
  F.s1 + (F.s2 * Real.cos a + F.c2 * Real.sin a) + (F.s3 * Real.cos b + F.c3 * Real.sin b) +
    (F.s4 * Real.cos c + F.c4 * Real.sin c) + (F.s5 * Real.cos d + F.c5 * Real.sin d) +
    (F.s6 * Real.cos e + F.c6 * Real.sin e) + (F.s7 * Real.cos f + F.c7 * Real.sin f)

theorem row_eval (s w u v d : Int) (a b c d' e f x : ℝ) (hc : (u : ℝ) = d * Real.cos x)
    (hs : (v : ℝ) = d * Real.sin x) :
    (row s w u v d).eval a b c d' e f = s * ((d : ℝ) ^ 7 * wave a b c d' e f x) := by
  rw [← wave_numerator (d : ℝ) u v a b c d' e f x hc hs]
  simp only [Form.eval, row, waveNumerator, modeTerm, harmonic]
  push_cast
  ring

theorem witness_bound (k : Nat) (a b c d e f m : ℝ) (h : ∀ x, |wave a b c d e f x| ≤ m) :
    (witness k).eval a b c d e f ≤ m * (witness k).w := by
  unfold witness
  extract_lets w k1 n0 k2 n s u
  have hw : (0 : ℝ) ≤ w := by simp only [w]; positivity
  have hs : (s : ℝ) = w ∨ (s : ℝ) = -w := by
    simp only [s]
    cases (k2 / 2 % 2 == 1) <;> simp
  have hd : (0 : ℝ) < ((4294967296 + n * n : Int) : ℝ) := by
    push_cast
    nlinarith [mul_self_nonneg (n : ℝ)]
  obtain ⟨x, hx, hy⟩ := circle_phases
    (((bif k2 / 4 == 1 then -u else u : Int) : ℝ) / ((4294967296 + n * n : Int) : ℝ))
    (((131072 * n : Int) : ℝ) / ((4294967296 + n * n : Int) : ℝ)) (by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      simp only [u]
      cases (k2 / 4 == 1) <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring)
  rw [row_eval _ _ _ _ _ a b c d e f x (by rw [hx]; field_simp) (by rw [hy]; field_simp)]
  have hb := abs_le.mp (h x)
  have h7 := pow_pos hd 7
  have hww : ((row s w (bif k2 / 4 == 1 then -u else u) (131072 * n) (4294967296 + n * n)).w : ℝ) =
      w * ((4294967296 + n * n : Int) : ℝ) ^ 7 := by
    simp only [row]
    push_cast
    ring
  rw [hww]
  have hp := mul_nonneg hw h7.le
  rcases hs with hs | hs <;> rw [hs]
  · nlinarith [mul_le_mul_of_nonneg_left hb.2 hp]
  · nlinarith [mul_le_mul_of_nonneg_left hb.1 hp]

theorem total_bound (ks : List Nat) (a b c d e f m : ℝ) (h : ∀ x, |wave a b c d e f x| ≤ m) :
    (total ks).eval a b c d e f ≤ m * (total ks).w := by
  induction ks with
  | nil => simp [total, Form.eval]
  | cons k ks ih =>
    have hk := witness_bound k a b c d e f m h
    simp only [total, Form.add, Form.eval] at *
    push_cast
    linarith

theorem slack_combine (A B m l u t : ℝ) (hl : l ≤ t) (hu : t ≤ u)
    (h0 : m * (1 + l * l) ≤ A * (1 - l * l) + B * (2 * l))
    (h1 : m * (1 + l * u) ≤ A * (1 - l * u) + B * (l + u))
    (h2 : m * (1 + u * u) ≤ A * (1 - u * u) + B * (2 * u)) :
    m ≤ A * chartCos t + B * chartSin t := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hn : m * (1 + t ^ 2) ≤ A * (1 - t ^ 2) + B * (2 * t) := by
    rcases lt_or_eq_of_le (hl.trans hu) with hlt | heq
    · have hp : 0 < (u - l) ^ 2 := by nlinarith
      have hz : 0 ≤ (u - l) ^ 2 * (A * (1 - t ^ 2) + B * (2 * t) - m * (1 + t ^ 2)) := by
        have e1 := mul_nonneg (sq_nonneg (u - t)) (sub_nonneg.mpr h0)
        have e2 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hu))
          (sub_nonneg.mpr hl)) (sub_nonneg.mpr h1)
        have e3 := mul_nonneg (sq_nonneg (t - l)) (sub_nonneg.mpr h2)
        nlinarith [e1, e2, e3]
      have := nonneg_of_mul_nonneg_right hz hp
      linarith
    · have ht : t = l := by linarith
      subst ht
      linarith
  calc m ≤ (A * (1 - t ^ 2) + B * (2 * t)) / (1 + t ^ 2) := (le_div_iff₀ hd).mpr hn
    _ = _ := by unfold chartCos chartSin; ring

/-- Clearing the denominator of one floor quotient. -/
theorem floor_step (N Z m : Int) (E x y : ℝ) (hE : 0 < E) (hZ : 0 < Z) (hm : m ≤ N / Z)
    (hN : (N : ℝ) = E ^ 2 * x) (hZ' : (Z : ℝ) = E ^ 2 * y) : (m : ℝ) * y ≤ x := by
  have h1 : m * Z ≤ N := (mul_le_mul_of_nonneg_right hm hZ.le).trans (Int.ediv_mul_le N hZ.ne')
  have h2 : (m : ℝ) * Z ≤ N := by exact_mod_cast h1
  rw [hN, hZ'] at h2
  have hp : 0 < E ^ 2 := by positivity
  nlinarith [h2, hp]

theorem arcLB_le (A B : Int) (r : Arc) (t : ℝ) (h : r.Has t) (hok : arcOK r = true) :
    (arcLB A B r : ℝ) ≤ A * chartCos t + B * chartSin t := by
  have hE : (0 : ℝ) < 2 ^ r.e := by positivity
  have hEi : (0 : Int) < ((2 ^ r.e : Nat) : Int) := by positivity
  have hEc : (((2 ^ r.e : Nat) : Int) : ℝ) = 2 ^ r.e := by push_cast; rfl
  have hok' : (0 : Int) < ((2 ^ r.e : Nat) : Int) * ((2 ^ r.e : Nat) : Int) + r.l * r.u := by
    simpa [arcOK] using hok
  have hl : (r.l : ℝ) = 2 ^ r.e * ((r.l : ℝ) / 2 ^ r.e) := by field_simp
  have hu : (r.u : ℝ) = 2 ^ r.e * ((r.u : ℝ) / 2 ^ r.e) := by field_simp
  refine slack_combine _ _ _ _ _ t h.1 h.2 ?_ ?_ ?_
  · refine floor_step _ _ _ (2 ^ r.e) _ _ hE ?_ (min_le_left _ _) ?_ ?_
    · nlinarith [mul_self_nonneg r.l]
    · push_cast; field_simp
    · push_cast; field_simp
  · refine floor_step _ _ _ (2 ^ r.e) _ _ hE hok' ((min_le_right _ _).trans (min_le_left _ _)) ?_ ?_
    · push_cast; field_simp
    · push_cast; field_simp
  · refine floor_step _ _ _ (2 ^ r.e) _ _ hE ?_ ((min_le_right _ _).trans (min_le_right _ _)) ?_ ?_
    · nlinarith [mul_self_nonneg r.u]
    · push_cast; field_simp
    · push_cast; field_simp

theorem flip_mul (n : Bool) (A : Int) (t : ℝ) : (flip n A : ℝ) * chartCos t = A * cosOf n t := by
  cases n <;> simp [flip, cosOf]

theorem leaf_sound (g : Signs) (B : Box) (ks : List Nat) (h : leafOK g B (total ks) = true) :
    Covered g B := by
  intro t2 t3 t4 t5 t6 t7 a b c d e f hB hA hw
  exfalso
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, hlt⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩, ⟨p5, q5⟩, ⟨p6, q6⟩⟩ := hA
  have ht := total_bound ks a b c d e f tau hw
  generalize total ks = F at *
  have e1 := arcLB_le F.s2 F.c2 B.a t2 b1 k1
  have e2 := arcLB_le (flip g.n3 F.s3) F.c3 B.b t3 b2 k2
  have e3 := arcLB_le (flip g.n4 F.s4) F.c4 B.c t4 b3 k3
  have e4 := arcLB_le (flip g.n5 F.s5) F.c5 B.d t5 b4 k4
  have e5 := arcLB_le (flip g.n6 F.s6) F.c6 B.e t6 b5 k5
  have e6 := arcLB_le (flip g.n7 F.s7) F.c7 B.f t7 b6 k6
  rw [flip_mul] at e2 e3 e4 e5 e6
  rw [Form.eval, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6] at ht
  have hlt' : (13197031 : ℝ) * F.w < 5000000 * (F.s1 + arcLB F.s2 F.c2 B.a +
      arcLB (flip g.n3 F.s3) F.c3 B.b + arcLB (flip g.n4 F.s4) F.c4 B.c +
      arcLB (flip g.n5 F.s5) F.c5 B.d + arcLB (flip g.n6 F.s6) F.c6 B.e +
      arcLB (flip g.n7 F.s7) F.c7 B.f) := by
    unfold tauP tauQ at hlt
    exact_mod_cast hlt
  unfold tau at ht
  linarith

theorem Arc.split (r : Arc) (t : ℝ) (h : r.Has t) : r.lo.Has t ∨ r.hi.Has t := by
  have hE : (0 : ℝ) < 2 ^ r.e := by positivity
  have h1 : (((2 * r.l : Int)) : ℝ) / 2 ^ (r.e + 1) = r.l / 2 ^ r.e := by
    push_cast; rw [pow_succ]; field_simp
  have h2 : (((2 * r.u : Int)) : ℝ) / 2 ^ (r.e + 1) = r.u / 2 ^ r.e := by
    push_cast; rw [pow_succ]; field_simp
  rcases le_total t (((r.l + r.u : Int) : ℝ) / 2 ^ (r.e + 1)) with ht | ht
  · exact Or.inl ⟨by change (((2 * r.l : Int)) : ℝ) / 2 ^ (r.e + 1) ≤ t; rw [h1]; exact h.1, ht⟩
  · exact Or.inr ⟨ht, by change t ≤ (((2 * r.u : Int)) : ℝ) / 2 ^ (r.e + 1); rw [h2]; exact h.2⟩

theorem split_sound (g : Signs) (B : Box) (j : Nat) (hl : Covered g (B.lo j)) (hh : Covered g (B.hi j)) :
    Covered g B := by
  intro t2 t3 t4 t5 t6 t7 a b c d e f hB hA hw
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have key : (B.lo j).Has t2 t3 t4 t5 t6 t7 ∨ (B.hi j).Has t2 t3 t4 t5 t6 t7 := by
    match j with
    | 0 => exact (Arc.split _ _ b1).imp (fun h => ⟨h, b2, b3, b4, b5, b6⟩) (fun h => ⟨h, b2, b3, b4, b5, b6⟩)
    | 1 => exact (Arc.split _ _ b2).imp (fun h => ⟨b1, h, b3, b4, b5, b6⟩) (fun h => ⟨b1, h, b3, b4, b5, b6⟩)
    | 2 => exact (Arc.split _ _ b3).imp (fun h => ⟨b1, b2, h, b4, b5, b6⟩) (fun h => ⟨b1, b2, h, b4, b5, b6⟩)
    | 3 => exact (Arc.split _ _ b4).imp (fun h => ⟨b1, b2, b3, h, b5, b6⟩) (fun h => ⟨b1, b2, b3, h, b5, b6⟩)
    | 4 => exact (Arc.split _ _ b5).imp (fun h => ⟨b1, b2, b3, b4, h, b6⟩) (fun h => ⟨b1, b2, b3, b4, h, b6⟩)
    | n + 5 => exact (Arc.split _ _ b6).imp (fun h => ⟨b1, b2, b3, b4, b5, h⟩) (fun h => ⟨b1, b2, b3, b4, b5, h⟩)
  exact key.elim (fun h => hl _ _ _ _ _ _ _ _ _ _ _ _ h hA hw) (fun h => hh _ _ _ _ _ _ _ _ _ _ _ _ h hA hw)

theorem arcIn_sound (lo hi : Int) (r : Arc) (t : ℝ) (h : r.Has t) (hin : arcIn lo hi r = true) :
    Near lo hi t := by
  have hE : (0 : ℝ) < 2 ^ r.e := by positivity
  simp only [arcIn, Bool.and_eq_true, decide_eq_true_eq] at hin
  have h1 : (lo : ℝ) * 2 ^ r.e ≤ r.l * 16777216 := by exact_mod_cast hin.1
  have h2 : (r.u : ℝ) * 16777216 ≤ hi * 2 ^ r.e := by exact_mod_cast hin.2
  constructor
  · exact ((div_le_div_iff₀ (by norm_num) hE).mpr h1).trans h.1
  · exact h.2.trans ((div_le_div_iff₀ hE (by norm_num)).mpr h2)

theorem check_sound (g : Signs) (B : Box) (T : Tree) (h : check g B T = true) : Covered g B := by
  induction T generalizing B with
  | w ks => exact leaf_sound g B ks h
  | x =>
    intro t2 t3 t4 t5 t6 t7 a b c d e f hB _ _
    simp only [check, localOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hg, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
    exact ⟨hg, arcIn_sound _ _ _ _ b1 k1, arcIn_sound _ _ _ _ b2 k2, arcIn_sound _ _ _ _ b3 k3,
      arcIn_sound _ _ _ _ b4 k4, arcIn_sound _ _ _ _ b5 k5, arcIn_sound _ _ _ _ b6 k6⟩
  | s j lo hi il ih =>
    simp only [check, Bool.and_eq_true] at h
    exact split_sound g B j (il _ h.1) (ih _ h.2)

end Cover

namespace Cover

def tree0 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [66097967251784888, 30424107359959830, 27616859318587948,
  27265349709628149, 1007290089996287]) (.s 2 (.w [1205975733662190, 1329616435165863, 27458742504340080,
  65873257494712600, 36948221427225792, 30685379876496241, 27505657758351359]) (.w [37085844104946692,
  1369400876842259, 65662569683898583, 1057683034437916, 30711835283386063, 27697316378968063, 27612379132942719])))
  (.s 5 (.s 0 (.s 1 (.w [31308319048154664, 27428671218485512, 67287843978490298, 2296949059716630, 36194685835804671,
  1444355713484695, 27528444267258793]) (.s 1 (.w [67388037265289793, 1087480029772027, 2304250330064324,
  36300307671547903, 965480384774496, 27677397480525652, 27564397914079593]) (.w [1093825539129762, 36255229307193713,
  67400131636548627, 22445292943523985, 2324174481266770, 880708813848575]))) (.s 1 (.s 3 (.w [30564775214898476,
  36245214039199617, 58439386812496145, 27396023439076560, 30925688745647804, 1035408168071635, 10752262812713441,
  36049344142508031]) (.w [66814985347537033, 36991626380211755, 36357125975016020, 31071512516171466,
  2542278876272916, 830406156877823])) (.s 3 (.w [36249798856146943, 1080041820939019, 36041796018216383,
  27459458846228322, 58383175056307721, 902162885133575]) (.w [67146969205424810, 2268913153589914, 36404885455890474,
  817624334204927])))) (.s 5 (.s 1 (.s 2 (.w [38872890702928578, 30958399691116055, 30522581388556447,
  36225869508551193, 2237164945881403, 27655397498159103]) (.w [30744407620673408, 36137051697592592,
  30797046361500732, 36206410338162337, 27708861251059711])) (.s 2 (.w [22325377890109654, 30442660850033085,
  2462150451795588, 36418465166879893, 27700202596990975]) (.w [22230544917076528, 36180331795668705, 376858286162124,
  27751261168205823]))) (.s 1 (.w [65358552872891471, 36220425500757559, 30473514986042405, 2149415998682314,
  31032411088363876, 27788919441457151]) (.w [22336303871826194, 2166590489129824, 21803247103796410,
  30863979402299009, 27832625028661247]))))) (.s 4 (.s 5 (.s 4 (.s 0 (.w [2850080935861625, 1079579881758289,
  46550803470246582, 66086288286349561, 952864264421375]) (.w [3123370432370668, 66048630637648422, 918435806576639]))
  (.w [705766894627223, 3079254984948576, 66227710927602613, 66435860020929363, 66041204212679544, 839545847283711]))
  (.s 5 (.s 4 (.w [46448203926919971, 828907419870744, 65885215418316704, 37313242395185967, 63270167984904779,
  27524572138300779, 37185789317581471, 27591900701655039]) (.s 1 (.w [2689063900821470, 37214431231231068,
  65984101376073556, 27685427909492735]) (.w [65958811668436447, 37383143373016770, 771666896588593,
  27730507886231551]))) (.s 3 (.w [65724271327830435, 37142299986183332, 46202097149698737, 56365229151494077,
  27771464694366207]) (.w [45932866714540971, 31156448729962664, 2678963153908221, 65620370767549196,
  46233520683926693, 37205190371510771, 27843001669648383])))) (.s 5 (.s 5 (.s 0 (.w [2923956971463599,
  67050007492650540, 47294394380585567, 57973469005357885, 28449887934500044, 1017391853076479, 810475989997100]) (.w
  [30808247104653935, 57846338931481715, 786082094383103, 66832098749240059])) (.w [676680687419391,
  67033033245412142, 66697818570532410, 2801015018377179, 533111685541722, 27751678740036775])) (.s 5 (.s 1 (.w
  [30929331170479057, 27541486044439650, 65941768014776938, 2686938886774483, 66348106300534882, 27821286314999807])
  (.w [2638004434569705, 58116886686010126, 58493194112550561, 27654795830475480, 27862724159471615])) (.s 1 (.w
  [30913114028313090, 65757053779546470, 37381203445509971, 2400790861577573, 27921960348418047]) (.w
  [2509637808964272, 37333177129423122, 27959275024285695])))))) (.s 3 (.s 4 (.s 5 (.s 0 (.w [27505679073086012,
  3510673026888954, 29793749516071675, 36218124338078879, 826987857625742, 909845871984639]) (.w [45163215474488586,
  65578452081517450, 880846252802047])) (.s 4 (.s 3 (.w [1326520168217947, 30098724041106490, 994576986800127,
  27638514170254743, 65198571543770556, 56149608053407266, 65402266063749219]) (.w [56210972510607373,
  27692714063192011, 65402049567981374, 65269218385657425, 1155612911752738, 27860877595984157, 799482392346623])) (.w
  [30042645157728366, 56199135822831178, 65297607644759886, 65446576507871720, 27724941608615935, 711209175356019])))
  (.s 5 (.w [27616826223353686, 36282003533981637, 45052763826028543, 751849231774062]) (.s 5 (.s 1 (.w
  [2093402424993800, 36207463541000958, 65259459794499853, 27792492854247423]) (.w [27932886362803535,
  27760412147419404, 65052546431901981, 36308760167186431, 21917046313271722, 563690006844395])) (.s 1 (.w
  [65137348187829311, 36083761722554628, 27904230723420159]) (.w [21737826145836642, 36305150325478407,
  28468147597250140, 65103199406132038, 296690677947374, 27946424482136063]))))) (.s 4 (.s 5 (.w [2942568464160281,
  3831111750348638, 65813884677465264, 766016007176191]) (.s 5 (.s 1 (.w [27804146978687983, 3159105086115145,
  65639895924898908, 56186914997269100, 598271764463615]) (.w [27924575186029431, 65589519728777603,
  56252324999189512, 601501579870207])) (.w [65385215472542708, 28290917101092521, 362497098274222, 36993099441112053,
  56332933459844629, 65659814307298632, 27943469544636415]))) (.s 5 (.s 0 (.w [36141658486352890, 3239714111880038,
  66690947597634683, 27842667111574902, 28349619725573052, 609679197601791]) (.w [66656037843386106,
  36054126321040489, 3042143956299553, 578068238303231])) (.w [848687386540037, 36378787383244790, 65674585744346860,
  3447999921224408, 303946245603327, 27990705360688998]))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [929568361807871]) (.w
  [63194507464815629, 30261311474598268, 37131542988376325, 1694631213545750, 828482011529215])) (.s 5 (.s 3 (.s 5 (.w
  [38429451454739298, 2698064302804357, 47504196226463619, 919054281867263]) (.s 0 (.w [27584299771744053,
  30625523113035328, 38621249368581104, 2246719241760191, 919466598727679]) (.w [22419660776046857, 38715732732924305,
  30250107830636102, 755914244095999]))) (.s 1 (.w [30742276539653295, 991561218066472, 27682068886576122,
  785120021708799]) (.w [30418883847975241, 67321379087023732, 47398027243918922, 736741510086655]))) (.s 0 (.w
  [30663319060326348, 38953913167978099, 30433864604002200, 22337747330187663, 581800654273476, 27822591985057791])
  (.w [22250405025391007, 21727930999767680, 536149357494271, 27996532350397599, 2005785334671997,
  30669023191399377])))) (.s 4 (.s 5 (.w [46641837852401371, 37879001866403782, 37738332955394943, 46575593976168320,
  803124524613631]) (.s 1 (.w [63086133268068186, 767287649452386, 37306204048949179, 63177728722985684,
  679635624919039, 27831914182340976]) (.w [54059950116279177, 37300323244079820, 30661187714043693,
  584802747023359]))) (.s 5 (.s 5 (.s 3 (.w [47203756748809403, 67118244822055984, 28157686843233099,
  733168097296383]) (.w [3039673890861249, 47159222686462750, 67120719002173038, 38238475937647913, 28524230614743493,
  38068058682371825, 668296911257599])) (.s 0 (.w [2737789005745804, 47037526992019876, 66890233243005170,
  605143712137215]) (.w [38307744264210555, 58123345891769288, 574494825512959]))) (.w [27991320713035498,
  2596498333632867, 271453147712265, 30634799398355621, 37648515406929067, 348339027574783])))) (.s 3 (.s 4 (.s 5 (.w
  [827245060947967]) (.s 3 (.w [1183592397531361, 29945552240279989, 56280908985082794, 27930631837962937,
  65189227238942371, 699083236835327]) (.w [818655126355967, 39975494645661376, 36885825268161040, 30179536480138054,
  65038931699469746, 27953046538853163]))) (.s 5 (.w [55362558430647685, 29186265618943673, 29863698022981107,
  38566608497286337, 36142281192875607, 677093004279807]) (.s 5 (.w [39075888940561358, 28090154383089561,
  29991037398126396, 36324655637576348, 279367020820625, 505844068253695]) (.w [30340680220990185, 64892838610320579,
  28065236564325625, 200317274685439, 30739459926958019, 415601629837657])))) (.s 4 (.s 5 (.w [699770431602687]) (.w
  [40049711089727208, 28293548075545813, 390051749953535, 54047044010994749, 507509534177467])) (.s 5 (.w
  [28692521612194914, 539035575517183]) (.w [360296216526847]))))))
theorem root0 : check ⟨false, false, false, false, false⟩ start tree0 = true := by decide +kernel

def tree1 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.w [46829231458141489, 1072463471711140, 867697451708165,
  30438606440616133, 66643393230506695, 29996190741042721, 27333790347034623]) (.w [10642589832007471,
  30787563581128941, 45317340814069463, 27254433129332781, 30339718656067099, 10457256285010983, 66153494155660136,
  964890172850175])) (.s 0 (.s 2 (.w [27448276995276799, 1279260723299932, 1513755648530787, 30952626917080219,
  46302106641363019, 66176994019467195, 30508427861804280]) (.s 1 (.w [65867414974797901, 65635967693722130,
  46068002743689677, 30424105838063113, 1309596613568871, 30734580402678828, 27558090719100927]) (.w
  [27532026495215750, 46115991570087935, 868070301796996, 27565863793160177, 30368375895879221, 65791135489067734,
  924014746961845]))) (.s 2 (.w [66121822148500836, 31057081161009857, 1513443534389214, 27515209765617663,
  30565947871580377]) (.w [46106336514012427, 65744213855737327, 997188326916095, 30756161607566723,
  46057582201254780, 1039608626606834, 27675558004677560])))) (.s 5 (.s 4 (.s 3 (.w [55281463191408951,
  892807576359621, 45230678551298047, 27487746727268600, 30612535347284862, 30842745218678912, 27408519342932633]) (.w
  [55147314806364558, 27572590528692223, 794019755374644, 30381569006572772, 67405011486927571])) (.s 1 (.w
  [27494632111903564, 36108786489884671, 55417046944048305, 31168475247622252, 27631775682740962, 2699990593591167,
  67161812662163253]) (.w [27663987432751103, 55381495407531562, 30687441178092267, 45037908289859912,
  67326121990577965]))) (.s 0 (.s 1 (.w [45049761385698837, 30723929616284611, 36094105865986821, 2355292264255900,
  55483978264393050, 30983344880218378, 27705768874606591]) (.w [55532894759802571, 645803988008758,
  27794427349175524, 66813542149959824, 27640347932753919, 30840550182958441])) (.s 3 (.w [36141302474082287,
  65430631417914343, 45083343993176063, 27525406444467107, 30372291337183056, 30821923971001799]) (.w
  [66864532244170213, 686645011546111, 36154400980353817, 27880252629159171, 31004443511373412]))))) (.s 4 (.s 5 (.s 2
  (.s 0 (.w [66494822372425731, 46607762454444192, 66647862158834494, 30462452270639796, 3266789713321375,
  27408557137723391]) (.w [30669298870652817, 27557953280147455, 66460129445897458])) (.w [3342243640704473,
  637235707772927, 46561396135747447, 66697409939271120, 856825712106695, 27585356838420642, 66342677190945686])) (.s
  5 (.s 0 (.w [27552387002531839, 30661463202149498, 27640046734446799, 30510419145846297, 66068767150182435,
  2889861854717858, 46306196637917210]) (.w [30748672331943015, 27663300237983743, 66033666028052741])) (.s 0 (.s 2
  (.w [27738336956449245, 37075974879598810, 30638167891088593, 31021964861424227, 2044067037840236,
  46218452309901311]) (.w [31205995706099421, 66047457798739848, 45588919608182492, 27699482931029006,
  46154886793920511])) (.s 2 (.w [45973905400729964, 37198196354580479, 65891044263796130, 30891274791012628]) (.w
  [65442593201163010, 65904732496136023, 31194589034979858, 27689452210307104, 46121832725610495]))))) (.s 5 (.w
  [3539328534880769, 2909998371962413, 563843306618879, 27651022267869175, 3214011829062338, 30637617214991241,
  66875185581740401]) (.s 0 (.s 2 (.w [2945130694621175, 66070827077991959, 46013080609779031, 27597054662410239,
  31134806122129580]) (.w [541453033764219, 437819316073930, 31244753482073602, 46165753512442937, 66749977959581515,
  46368564692521916, 27867878120226815])) (.s 1 (.w [27936550961024143, 27780604384772095, 65894981631281129,
  30908235148754401, 2838395026183727, 31433526418002025]) (.w [65974181537267662, 396305222336511,
  31289084218764485])))))) (.s 3 (.s 4 (.s 5 (.s 4 (.s 0 (.w [4288370539807541, 3970131453783578, 65935864684614162,
  29843094511915320, 1064575305161528, 55811359652086597, 27349563781638823, 935065919946751]) (.w [65683387288399180,
  66238568273980640, 4172097449059355, 45169467628772635, 29871263806707210, 901736973729791])) (.s 0 (.s 0 (.w
  [27292242905020353, 3771256740576896, 3382442182618511, 30101195481486180, 45266221255922332, 55551329059134297,
  845593161236479]) (.w [3713188594777958, 4277787445478663, 45249870146165265, 30143320631279628, 827794816761855]))
  (.w [65949465945112798, 3848153587669275, 30064153669742314, 45078509007868418, 30246741826674559,
  806148181590015]))) (.s 4 (.s 2 (.s 3 (.w [27536169206022143, 1261898291620093, 30028217743774756, 1028295159674033,
  30380951105562976, 39982024678198813, 65574276065740955]) (.w [27692952094912295, 764168805195652,
  40213539784911477, 954925848723455, 30385280125549592, 30594530200675245, 65704422330535135])) (.w
  [65578424556790094, 4135745044991005, 30023004758788401, 785732131162678, 65441359379634889, 27576576258342911,
  40526213839520110, 56056632021938937])) (.s 5 (.w [27630040011243519, 30139471437509959, 65597558717349676,
  65417786285911907, 4106813764686956, 3572245102067667, 644715639795490, 30316220666647269]) (.w [27770708780122111,
  65235884717863351, 40332079584219113, 56317336565298160, 31064021066430003, 65571033604508709,
  30520523706878303])))) (.s 5 (.s 0 (.s 0 (.w [3372272612697999, 36045605136374926, 808784418300617,
  27727768754928001, 684377268813823, 66985065890541688, 55392011086797618]) (.w [866011981228487, 67094604722346833,
  55411491504178750, 619780960681983, 27408076755792070, 45064426678955377])) (.w [55436693049371740,
  30969875800476173, 603901612090107, 30198224696952450, 38930133699959982, 45043761574576127])) (.s 4 (.s 0 (.w
  [55614129264094014, 507574314108112, 3157660250309267, 27829257774301183, 36090199581832574, 30360543049834832,
  30597760425687804]) (.w [65308864876968678, 27611033220561599, 45127460911714945, 500483949068287,
  31163320955738382, 30664076144329485])) (.s 0 (.w [36093324607619071, 27856245030442142, 27763933143643597,
  31039076970375054, 429502740425250, 30666411659635130, 55676082704816276]) (.w [27810651787109079, 413148435334092,
  36096691861979135, 66875321166549396, 30897102849982493]))))) (.s 4 (.s 5 (.w [853221023154175, 494671983457899,
  66000528347434042, 30134523667238882, 66686548541504008, 46415612991621285, 3664537696381103]) (.s 2 (.s 4 (.w
  [27741215252693145, 675237578407935, 46274752224012784, 40327202029666250, 45963330390802771, 56372099489413628,
  65841591003592844]) (.w [4234150827726080, 30934828463021198, 40478383391276344, 27795348618666201,
  45967963729728311, 626638933685916, 65566084507111852, 492031453429759])) (.s 1 (.w [4040019558291387,
  45922546289340267, 4158834129825089, 65363631944972062, 27820058993990148, 56280845048353649, 494711513022463,
  65450505778107468]) (.w [4133202890491401, 65415518141835576, 56389760097912015, 65607176020060651,
  56192398486149598, 46050436177173214, 40527998674524748, 422075026112511])))) (.s 5 (.w [3052247058706002,
  67007057063499518, 548862460690431, 27788234320156874, 55570282451005615, 36198062841989241, 3344509610098314]) (.s
  0 (.s 3 (.w [2948067346578861, 31099618852960063, 55699955151943516, 36309941498571956, 147278285157302,
  407162899660799, 3277165384310867, 27928680583625384]) (.w [27993245606570652, 66597694364844108, 3161166106683453,
  45972450038299129, 2412812011714393, 291989056651263])) (.s 1 (.w [28235874226430376, 31448987604281462,
  65910705719773952, 45887296297180429, 334938729611263]) (.w [30985406063640878, 293775763046399]))))))) (.s 2 (.s 3
  (.s 4 (.s 5 (.w [30431186010790745, 1003785396682751, 30169568512038702, 46606586930961019, 66810793320840345,
  900172343704565]) (.w [39988551318973653, 46480891991556095, 66118582562503068, 754326369377835,
  30419512218027652])) (.s 5 (.s 1 (.w [817967931588607, 30326387863111625, 27627985078132943, 55311880649239896,
  31136797548323799]) (.w [30327212254964829, 55201620485013294, 31136864535287355, 38578843637994603,
  38961745693006367, 47382566444406178, 743338579853311])) (.w [38904226746702197, 55510796573553040, 501171143835647,
  30728948411271782]))) (.s 4 (.s 5 (.s 5 (.s 0 (.w [3566680312777751, 66884873728422273, 46890534952233522,
  37922371813141020, 46656216927614636, 841057675771903]) (.w [31263307677754282, 3358939800998490, 46777762772430579,
  66560862704474518, 807660010078207])) (.s 0 (.w [3266925035530899, 30645107294185634, 66819864456030464,
  3716006233331293, 46496730670402396, 724372004274175]) (.w [66179882390829550, 66937100801238339, 30232381686535909,
  38008337923044506, 3035064936696333, 46517887035243309, 691798972301311]))) (.w [30221795476857936, 709641515986255,
  439131469584133, 54132533602834286, 30776225477957359, 46338986272096255])) (.s 5 (.s 4 (.w [3200889019863499,
  66994137231203448, 30450974611368293, 469162618261316, 31195825405869855, 38114645146297284, 607548893822975]) (.s 1
  (.w [381324376408063, 2853304884801937, 31437374103006642, 67049113745702426]) (.w [46823402867779686,
  47118889744192435, 3129899078778550, 38453983075247999, 67128690179810503, 540341245575167]))) (.s 3 (.w
  [404414120591359, 3561180807014136, 27975027039499339, 66696307336783351, 2983321097635544, 30937715913138644]) (.w
  [30833399351410174, 46369667814029727, 2783214615509282, 246957393718777, 28080772149116605, 31044023953402883,
  306213988335615]))))) (.s 3 (.s 4 (.s 5 (.w [4096093506929894, 45162239026742021, 882632959197183,
  29976335570905005, 835865126298734]) (.w [40309814929817267, 46269546983090585, 65998530177453296,
  30945136680889053, 709047560962047, 30236784250836836])) (.s 5 (.s 0 (.w [55302721146370417, 55436348572013785,
  45045009440593521, 36093751579847216, 3734285394593659, 630157601669119]) (.w [38994936288269680, 30663937443803163,
  45070695716884628, 55275136838186792, 66971459757683308, 595660424347647])) (.w [438911297912831, 55595386742148152,
  67378485147744826, 38909725064144464, 30557287796362862]))) (.s 4 (.s 5 (.w [3850421998975092, 46367720068048397,
  29514329529246696, 66239255339990400, 648368263004159]) (.s 0 (.w [3409310907793741, 246773991546587,
  4503600037764621, 29690250472910579, 46241572227128743, 444271417098239]) (.w [65814777759265015, 30272099983508555,
  46136420859667916, 111741063575754, 3970267769893366, 40252365262926538, 411629665648639]))) (.s 5 (.w
  [67068148297636519, 3401203530349094, 66813061094638058, 28698422997521066, 472240244129791]) (.w
  [27842808470818249, 30854564046578930, 28149563156482068, 295150152581119]))))))
theorem root1 : check ⟨true, false, false, false, false⟩ start tree1 = true := by decide +kernel

def tree2 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 3 (.w [36121769933325857, 10508245540422133,
  3159929833379556, 18124633622424446, 30116176046519455, 1150913796374527]) (.s 0 (.w [3348770468329171,
  36337571763564012, 1073810543476735]) (.w [67376904733051945, 57327093369125311, 36330660112116157,
  3367461642929475, 30677199643894719, 36553922918459097, 1039382085631999]))) (.s 1 (.w [27377289775808511,
  36324468463946500, 3274139484135554, 36459839205820707, 30524366969545122, 27328573125286323]) (.w
  [36801566747091191, 3221020549278144, 30173214382003213, 981039249883135]))) (.w [27453224797601791,
  56403161021084032, 1855428484682786, 30862535897610833, 36867147288266934, 30327489663829743])) (.s 5 (.s 5 (.s 1
  (.s 0 (.w [27259442388019353, 36104594601803775, 2603578569256712, 1172254530799622, 1006770087106926,
  67377110730562235, 3052936733914139]) (.w [30541342281589411, 991721078288733, 3060766006142206, 58043974790470629,
  57735836825711365, 805064209813443, 67254515317582556, 36168228837261311])) (.s 0 (.s 0 (.w [64135444681892394,
  67306466924407038, 3100830020314169, 1176292733803099, 36161319431753337, 2719375203366314, 1016842097262591]) (.w
  [1176653921750980, 31515370563064383, 64066377135493937, 36208086133768191, 57975805360642254, 2645702706367970,
  2979886182344900, 984057896707895])) (.w [57836304801318965, 946933553237985, 57395057365035163, 29979765364391892,
  64130676642273551, 36220936675917823]))) (.s 0 (.s 5 (.s 3 (.s 0 (.w [29826865269565366, 64104698229429232,
  36199337729704220, 968051268780031, 2460233550886180, 1103457600358536, 2783423903567167]) (.w [2714489007600398,
  30079822259652246, 969814731255529, 1282586117535327, 27321371129030475, 2353924287259302, 36219493566906367])) (.w
  [63952274107218059, 67338284050026660, 2680958120610761, 27479206575981499, 948191340003327, 36296711517752883,
  2812966639593254])) (.s 1 (.w [36323834213635386, 27446971325218815, 2797375180008784]) (.w [30035222751386755,
  63989244614094732, 36313802858992598, 2469513805947332, 804224036241407, 2703700401272955]))) (.s 1 (.w
  [3386083634956839, 30922115703192869, 27339527894919042, 905315402238980, 27552547741840999, 10625544918600078,
  36310753032011775]) (.w [58135577894730604, 58334039907443572, 30564225123132333, 860940458433178,
  27566494872716715, 1011153596009528, 36373287755841535])))) (.s 0 (.w [2490055061597945, 2202532015899246,
  63857947567687091, 27727621668208639, 36495569246072560, 30601200650456577]) (.w [36537046268903423,
  27606619187724024, 541869021547567, 2496857342160758, 30655762612524294])))) (.s 4 (.s 5 (.s 3 (.s 5 (.w
  [66859447289288769, 1072861434099338, 66321854479768217, 36841913255000011, 925376473726975, 3577194650696001,
  57320910705443139]) (.s 1 (.w [839974541768472, 27444428704579583, 723511513433660, 36729664937387867,
  66463350244760608, 36861826428261015, 3227759048163011]) (.w [2908691957970527, 27305759164852530, 3308293757031314,
  36981695170904329, 835834995539967]))) (.s 5 (.w [29303090327253231, 1031273187377151, 66377794138878492,
  3419002434939263, 36979398935083584, 57409699146239074]) (.s 0 (.s 1 (.w [66102570342416383, 3133395738830366]) (.s
  0 (.s 0 (.w [29577621213141939, 37081310610906315, 63312014564156948, 66064156294379598, 896857890881535,
  2784660310666834]) (.w [37174230304185227, 63319789181324524, 66021277551910818, 880640094371839, 29585662140658627,
  2919210739400672])) (.w [2850354528214226, 37207782704373197, 880640094371839, 66184829347240224, 29504367074082777,
  58045417888783626]))) (.w [37123744777006029, 66130474527517147, 29601534423202625, 777698318221311,
  3106121787984214, 2920719885193752, 57543148088833768])))) (.s 3 (.s 5 (.w [2979611291560141, 660540638059236,
  30454823176475017, 27625460899960227, 27552359607759867, 589686595639384, 66264268157078090, 36992587680186367]) (.w
  [27668092928838867, 30863498064541184, 2331243565858988, 3156767607259869, 37098896710696959])) (.s 1 (.s 4 (.w
  [30861710857012289, 2965732257881124, 27528833468028471, 46277362331327651, 37067010873491455]) (.w
  [66115354584669713, 37229120119111679, 27632348012524248, 46209182762822653, 30938058511673627, 2829946888214016]))
  (.s 1 (.w [63245907026184294, 27625722130407945, 2878391261566523, 611337870643514, 37138960165634047]) (.w
  [27653895789907116, 771021119561561, 65976333110952506, 2676979838147476, 37268290220851199, 63268883762611409,
  37173325319779937]))))) (.s 5 (.s 5 (.s 3 (.s 0 (.w [57541430278113669, 58026863739121795, 708183972572720,
  63935977760856390, 67246750774602564, 932179701923839, 3123102317897344]) (.w [752340831305727, 36363309698161909,
  67020869769852642, 64144758505368768, 47478837776914663, 3314616724960190, 57653925376597602])) (.w
  [28388738078661334, 2918957387258999, 63779027395018751, 57669351617095214])) (.s 3 (.s 0 (.w [633318697598975,
  63860476530989941, 36488418852546459, 27678647421556044, 30982038686978034, 851307774389023, 67097628958410624,
  2957830436349060]) (.w [630638638006271, 36564764940668724, 30886381420167744, 36724930600047203, 57729171056282336,
  67057840411722285, 2959820265282695])) (.w [64031578734441197, 58082595722625298, 363729176869456, 748561260085247,
  66909131911159852, 2915367295357232]))) (.s 5 (.s 3 (.w [36787130532998173, 384163309833924, 31207782935475970,
  27731889585774377, 36524677334084935, 575319459233791, 30666273101592112, 2746039486251608]) (.w [345536712242169,
  31143736150306945, 511891382206463, 37296000975528512, 2740820209428352])) (.w [22481164700496750,
  30814300810640832, 561438124933119, 37377604327157455, 2594125228464597]))))) (.s 3 (.s 4 (.s 5 (.s 0 (.w
  [45341386045086200, 36353290388111359, 55789427106005829, 27454134457925079, 29776914230703564, 3645090019989569,
  29999146492815654, 913059121800408]) (.w [3338873737052030, 796600436987090, 30195270656331649, 3655807641439069,
  36064334465443822, 1028897549843350, 36387856284909567])) (.s 5 (.s 0 (.w [27624954769965055, 36432072582793946,
  660989842796806, 30306457996917619, 3447725054547597, 56133868623504381, 56284965826457762, 30059146116597936]) (.w
  [36124600752276672, 674778220645192, 30182283952469436, 3293588248560713, 65149580847332329, 36671530284875775]))
  (.s 4 (.w [56307063560662700, 869451893116825, 65150354058197740, 30009744800898035, 28012322411159836,
  36986196768849919]) (.w [27903749687083007, 31055087468262173, 36939639573335736, 56367645764917188,
  65522236549897882, 65083882069894169, 30317531513929169])))) (.s 5 (.s 2 (.w [3206176520548394, 64228497810204842,
  64188534267735489, 767757371913449, 30103877236006643, 36371844646830079, 3256757601293724]) (.w [29898403208357444,
  64368098550582909, 599617698354112, 3264726301544179, 36181216818364415])) (.s 5 (.w [27753671419223698,
  36230813541999677, 27848155630403583, 30202694493711614, 30481762098140366, 2564267797017880, 36397313501256144])
  (.s 0 (.w [2172500617083738, 65044225251120227, 36350572397020647, 28029643768463359, 55748068448964233,
  30220283966039475, 30537702819629788]) (.w [36519728960765951, 64784259971333487, 28097773364166013,
  30593160105556796]))))) (.s 4 (.s 5 (.s 2 (.w [57298575917230940, 789175433341700, 685594845946957,
  36961389037748223, 3607498721781222, 29417436090753636, 3502496895067365]) (.w [3618562072612334, 65808110200367137,
  3504764940136218, 29410775142690808, 36697266544526374, 724715601657855])) (.s 5 (.s 3 (.w [3269400645730576,
  56359667432782283, 534482439807013, 27658627889499726, 27827216109643564, 36831852824100863]) (.s 1 (.w
  [65584635124970563, 36903183640952831, 56404260969469108, 3160759389170413]) (.s 2 (.w [3098702301477367,
  440530340152937, 36988739389489151]) (.w [3156841639349952, 65601067144524064, 36967612636797996, 28069775942877183,
  29349758508209949, 36907230356055597, 487146825787029])))) (.s 3 (.s 0 (.w [28009852559163391, 30515296925212537,
  317374183822747, 36907088245473097, 2997407599813749, 56559993565126588]) (.w [3038638288560083, 56534219174492275,
  30551099027785849, 460283055177727, 36973124602580576])) (.s 1 (.w [65394500761152562, 2825823384669717,
  37253932756767131, 433826056634367, 36936875360557701, 56667063665836269]) (.w [28006209096079463, 2977272446290036,
  65584428681897856, 328135542610503, 37080960927268863]))))) (.s 5 (.s 2 (.w [57666706826092261, 523158412708688,
  556911809851579, 36444618572693503, 3198486470883031, 64150875112832437, 64110906421877282]) (.w [64288112454242044,
  825823280288132, 36210067514906822, 28805082940503470, 410255276113919, 3219169725453042])) (.s 4 (.s 0 (.w
  [65257737977257465, 30583880068704301, 56214800388047357, 426266914193407, 27916418226248829, 2952469686513611]) (.w
  [2978994460460372, 65197820074892445, 36758344986038453, 30712660222489659, 3159103218873396, 406427489144585,
  328616537751551])) (.w [30890642502525084, 190078072651775, 36303702383368690, 36609205920068831, 28198708317102357,
  2778747441363774])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [922146658320383, 29977367370596012]) (.w [1680831604703755,
  37138622190582735, 1000693020229631, 30252388846646904])) (.s 5 (.s 3 (.s 5 (.s 1 (.w [64155816285962239,
  2419684400854141, 1265829324757965, 958143875783971, 38610455811894797, 22464603146533578, 29879988542840635]) (.w
  [47438910216732671, 38425649579946000, 67475311562557322, 64153684661837184, 30352467458589070])) (.s 5 (.s 2 (.s 1
  (.w [2420582460549566, 38560153138665542, 58458490999303103, 30232175439856926, 63989858749644799, 987626620605347,
  975708541439769]) (.w [47352035317850832, 38513074822447103, 30338990603851820])) (.w [63999548195864575,
  30157825179961250])) (.s 0 (.s 1 (.w [30422456251052262, 2395848255194599, 22500612247355459, 63955212928731522,
  38633198330624745, 918779403960319, 30234512260672116]) (.w [30260484141744127])) (.w [36375830376480767,
  22479309301036639, 945404110067978, 30302408414729184])))) (.s 1 (.w [932269246905104, 30795741346573518,
  63978863633367039, 27669787806527763, 36405727667569762, 30380880774683428, 755462940327502]) (.w
  [47336756849774056, 607617613299711, 64076289096422767, 31177340790648722, 980996425469779, 30478609088182732])))
  (.s 0 (.w [2423396764601364, 36523054812388889, 27789469197271039, 63914825758074392, 30491592976900665]) (.w
  [22399594662437917, 563430989758463, 36515405603602579, 30540795521289629])))) (.s 4 (.s 5 (.s 4 (.w
  [29765844263558502, 37417565120156547, 63312790518066599, 3055130680629110, 29328105564866435, 37087011692222616,
  843394137980927]) (.w [3174154520032802, 30282749262623244, 37088251646113051, 29892973919076975, 29534604322041609,
  37864785157387893, 737772302237695])) (.s 4 (.w [2988747709933986, 37425346959561664, 63305412761354239,
  29913662923445831, 27594539869913664, 732086120386873, 37134922816255757]) (.s 1 (.w [27771225980246794,
  2871722148976959, 37381058882174975, 593731370641150, 63188610652681301, 30018736333526822, 27830110857067520]) (.w
  [63166118382010367, 30328669824212358])))) (.s 5 (.s 3 (.s 4 (.w [3099181062222314, 67471599839468537,
  31085530640478702, 64090467289502687, 3346639681091934, 57620250964507158, 648024665620479]) (.s 5 (.w
  [3207005201171917, 67469057195825110, 67158858665319297, 63922020384804728, 57767035552953112, 37986615768827246,
  665067095851007, 47314737557698743]) (.w [47185269254195099, 63997087671186997, 63754099454492131, 2867666156494332,
  67001283943302911, 516907904008191]))) (.s 5 (.s 4 (.w [937266285091879, 38086888724841634, 47110778200538324,
  67398688870059349, 3359356153831326, 510791870578687, 57718383441382994]) (.s 0 (.w [47269468671327257,
  38084128305982915, 58075929640939742, 502614252847103, 57758859741721678, 28920467745737234, 67174595348888575,
  3023528314570846]) (.w [3090319172253727, 29140224235521666, 9020493355016789, 63965892528877442, 338580861878271,
  67356221099183074, 57890732558459768]))) (.w [3133334556718643, 57949897996045571, 2970335026051047,
  31486851966020044, 63825344505328248, 237434023362589, 67064025061891582, 38239025408636433, 475951095873535]))) (.s
  0 (.w [27847006448115421, 22489410932463292, 416440029020159, 2625238056596262, 38655324225111119,
  30585462533099574]) (.w [36952601203797639, 2500842238074755, 27978038008346117, 58354174613186982,
  31150058036633236, 37387385924401121, 381324376408063, 30656858339159955]))))) (.s 3 (.s 4 (.s 5 (.w
  [57469893210294793, 747393028980735, 29785712643102497]) (.s 3 (.w [30050889737699327]) (.w [56354371549859227,
  821403905425407, 40200688010620040, 36959253383183224, 28013895757200479, 30107732141364098]))) (.s 5 (.s 2 (.w
  [733335525643243, 29523954304259485, 64178419291380749, 544037889692398, 63932271828140031, 30029180415890349]) (.w
  [29332719704681135, 491550417092607, 36235555630959418, 64047419670670097, 29653489273222634, 620157705522858])) (.s
  5 (.w [28022268436907623, 36388680918630399, 358371472981582, 2568326591760772, 30046570210919330,
  30260621859805014]) (.w [28094514954502143, 64775738985698713, 36594299395913660, 36265107487776271,
  30450087396429849])))) (.s 4 (.s 5 (.w [2924769962220270, 29330647298593792, 958647100315697, 29772996090888137,
  36886970499279624, 57320155257527832, 658057709223935]) (.s 2 (.s 2 (.w [3177658886264885, 28020104091317442,
  37076013124943871, 2645499782560913, 30079487276389316]) (.w [28125453558951443, 37092643238313983,
  29849546788238761, 3039531705670262, 29798152244008479, 28161430161414585, 384209908575364])) (.s 1 (.w
  [36917778921037011, 29409053069502222, 29734996124857599, 28159994273185699, 37124836987597253, 451349523202047])
  (.w [40097127633990370, 29582712766139092, 36978303212306489, 399122720882687])))) (.s 5 (.s 3 (.s 4 (.w
  [47483166392426555, 64152180294066013, 3227892366433685, 538554539180031]) (.w [47326694544346284, 3063446732730932,
  67133019088657563, 64057478714753023, 238249319732824, 3351313305063666, 449872179409062])) (.s 4 (.w
  [3133748336866088, 57730064280444582, 38006825140809636, 459252263026687]) (.s 1 (.w [3022216053740060,
  64034837899165169, 57817132623295396, 29061407396138532, 373009319723007]) (.w [37956795125989115,
  67299526549573677, 156817845911551, 28981209786010388, 3139797282869070, 64019093800485367, 310559169500601])))) (.w
  [2825130467421793, 36647757309475312, 30514541666296695, 28232648524659944, 277557966536703]))))))
theorem root2 : check ⟨false, true, false, false, false⟩ start tree2 = true := by decide +kernel

def tree3 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 4 (.s 1 (.w [10305231983885284, 3596777490818446,
  1107548666040772, 36510363263732105, 3670928590369874, 66462248963187891, 27140482458976255]) (.w
  [27149347271475199, 66674043662400598, 3816406508990716, 10190855860200555, 30105388697192780])) (.s 3 (.w
  [27192296944435199, 36101815601209712, 31257672587057481, 10339400801116785, 30277461826267291]) (.w
  [36057397562317124, 27238766099348577, 67392847363722698, 1159387263754226, 930118117621759, 30368995476968358,
  3520708099471377]))) (.s 4 (.s 0 (.w [27269056599949311, 1001268170415986, 36707626377274302, 66499014096461734,
  3636085572532574, 29987264297237561]) (.w [66448163493495030, 970387730989055, 27187577611109724, 1171255150606135,
  3482497728746562, 36614689470061650, 10296456094702310, 30173355542114666])) (.w [27335598135357567,
  36559724780187096, 36439346200832396, 10600806466051313, 3263421637890517, 10488944023838699, 881877044953087,
  30316218947194151]))) (.w [27398455374643199, 56399518925371154, 36930080503158456, 36753311077815420,
  30430363377405815])) (.s 5 (.s 0 (.w [45157138678759283, 3068949762237289, 2693053745296273, 31311549497290516,
  27180477194436607, 30839860593515793]) (.w [27358299114311461, 3463737132892757, 36230419963707391,
  29988012495263929, 10559160409712044, 30991249834239221])) (.w [2677173374681087, 30711461762746586]))) (.s 4 (.s 5
  (.s 1 (.s 5 (.w [67328801206916205, 66448229310398463, 3437415800884823]) (.s 2 (.w [66428648393434340,
  66168612040919906, 27425805726384127, 30363565282705250, 10682587796247364, 36811075448258792, 27314363567326624,
  3235663169344524]) (.w [30268663314904898, 66647516825268762, 36812336492707839, 27262426732302056,
  66261038766115459, 10471965224416761, 3281842734574772]))) (.s 0 (.w [66484932681461376, 46575868768765880,
  66903976931403517, 30175006900782097, 3792698243339525, 27363820758368255, 3407253387516414]) (.w
  [66521801230357150, 30386286370308886, 27341280769998847, 66121079630660057, 3423511394335286]))) (.s 5 (.s 5 (.s 2
  (.s 0 (.s 0 (.w [30391464370341395, 46406992633620255, 27479406918238207, 30087176033280881, 36919357321981133,
  3132718641624139]) (.w [30271482968142540, 30437508077623347, 66099759471480071, 27426836518535167,
  46469780239078093, 36848091316605748, 2825202140960052])) (.w [66048640056657279, 46499938594719234,
  27389178245283839, 2957898846294746, 36857295641028451, 30135280682490587, 30496404887631645])) (.w
  [30026016919265981, 30407959597883413, 36846215194738687, 65989872664934871, 3197318644728932])) (.s 0 (.s 2 (.w
  [27552661880438783, 36981568397087293, 46385562224845392, 2698617685881782, 30444176000512710, 65992484131370353,
  2579872355621500]) (.w [46317897875027453, 30474345142914289, 36888958709268479, 2506827085548299,
  3139869285010837])) (.w [65956141232607456, 27495380963980331, 46418238894273945, 2605444941354681,
  2995756897844669, 30026014497759213, 36879406702002175, 30518327512641234]))) (.s 2 (.s 0 (.w [2072800862014705,
  37144944260455625, 46323180792446975, 56434497156527832, 37034956542747980, 27517455271495661, 2401484707416781,
  30692115137602242]) (.w [65885216910989349, 46356509738663935, 37022941941422251, 2683292494275263,
  30768876478798216])) (.w [56663408333913013, 1936794598287698, 36923112289206271, 37266510622950629,
  46257398198640686, 2797442474161956, 30573300156174233])))) (.s 5 (.w [30490628391537034, 27508131659513855,
  36609215534842104, 67251768255704475, 3124759890711377]) (.w [27453272473288043, 65619849987912196,
  66710740307982623, 2828012626116607, 30908595903446305])))) (.s 3 (.s 4 (.s 5 (.w [36268532864160363,
  36382152568340479, 3837640853914730, 3600832674903312, 29755399197579065, 29968500364374168]) (.s 4 (.w
  [3856883247412428, 29978399290620941, 65460406382710352, 27498307808489732, 36529555845939199, 56309319663694971,
  30192045774609517]) (.s 5 (.w [3630044966830553, 65374803336544197, 36720707054680397, 27655327387816950,
  606449382195199, 30256034530288359]) (.w [27562118297074124, 470041220874239, 65636722727141443, 56362931589614168,
  30422680534270749])))) (.s 5 (.w [67545816866683925, 55637974000021916, 3779571677423675, 377832236970215,
  3279845507336823, 30336696109550864, 36129402332905471]) (.s 5 (.s 0 (.w [2987929701975854, 55724913503364644,
  27851359567907121, 291933649132266, 36338790578520063, 30469190733601778]) (.w [36351915998576639,
  55726898250239032, 631761444477127, 30530555415313319])) (.s 0 (.w [55657296187085618, 28012463899279359,
  55892119179293983, 30634943956095477]) (.w [36451009484029951, 28065675023670576, 30685588198742307]))))) (.s 4 (.s
  5 (.w [36618272690405375, 586681448543474, 29994820201232250, 3882033957319168, 65890713404227407,
  3538095653199294]) (.s 4 (.s 0 (.w [65715578781075859, 3739723346250399, 29953759359454388, 46021053216050339,
  56718880155604861, 56375465849389055]) (.w [3660622786308215, 65581499589923160, 56251565867426200,
  30299691699427473, 56463014462750719, 65854756688142078, 36659899279301038])) (.s 2 (.w [65489757021818220,
  30528432501256607, 36889164867698687, 56505426762244077, 3285218725710016]) (.w [494848951975935, 30307558055051070,
  65304153074571603, 3876537082762443, 36725901193841037, 56439719934987823, 30546909704765010, 3663987961384308]))))
  (.s 5 (.w [67134462678745102, 36304526958898303, 287728449093631, 3281569136863060]) (.s 4 (.s 0 (.w
  [30680020651611601, 461998133356038, 27904574320803839, 65271420943964971, 159553328365540, 3109291565023081]) (.w
  [36611910857467821, 30729154061850813, 240504940985450, 65278019214625016, 343391225249791, 3117946694065340])) (.w
  [183755880792063, 31108826810079802, 55868183251930649, 36497081286392937, 28125798205404391, 348342899758667,
  2925737368144440])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [3967932812909071, 66876078323508409, 1084118464987135,
  31155830501300206, 30126428231971672]) (.w [30348719949873151])) (.s 5 (.w [47302158458028031, 67132538085464200,
  30581042115772049]) (.w [30599752198389759]))) (.s 4 (.s 5 (.s 5 (.s 4 (.w [66871747469880649, 3648044516215592,
  66678786230537100, 46692482830921959, 29478530493975918, 37855092797872819, 950940119072767, 29777189992688925]) (.w
  [66990288690047647, 37879563001897062, 66781451654118253, 811508300775423, 29863292101747372, 769663435064931,
  3530397743744944])) (.s 0 (.w [3258684346789937, 67116664141457859, 647238674512899, 46721204001701887,
  30047482904450962]) (.w [38087575488029827, 31198917360989553, 676611967942655, 66574821280110545,
  30123497017181052]))) (.w [63294035327014588, 46496766190682111, 30370453459183795])) (.s 5 (.s 4 (.w
  [758483520868539, 3260278449428907, 30096520839842206, 37756478913936816, 38242938559397887, 30773350407573148]) (.s
  0 (.w [67461979649829512, 2997687649442238, 47379477368907069, 293019848802303, 38048808563074718, 468209309115821,
  47102673212698679]) (.w [47074287822939735, 3302316044916007, 237219633692671, 67447342537374844]))) (.w
  [46701572854226821, 2865331595042016, 245878287761407, 30727573274817512])))) (.s 3 (.s 4 (.s 5 (.w
  [3849397049595255, 651185761550335, 29921120092319546]) (.w [30197949417914367])) (.s 5 (.s 2 (.s 5 (.s 3 (.w
  [55380555657165697, 36093805643956223, 47601713222258224, 30194451480914232]) (.s 3 (.w [55499708100217906,
  29819995836659789, 3616708152937278, 36147389641882380, 64163512867356671, 30428231144169772]) (.w
  [3479199788047332, 64069504623181823, 3680410593793308, 36244066620577068, 31183799192963765, 559899470395062,
  30687921115459550]))) (.w [3301285913066554, 3220746144247811, 36257495437541375, 30041618594138005,
  394068000422319, 63975739282590326, 30275053295676305])) (.s 5 (.s 0 (.s 2 (.w [29265232800782263, 551959298755473,
  3654090610841594, 47400085412603809, 442161303623154, 29414962956041077, 55407896837175532, 36155790611972095,
  3543451814730315]) (.w [29078923250344647, 554196854509281, 3700957970047057, 29221120279731076, 458640404967609,
  55383926304762663, 36052379303478667, 36118269777674239])) (.w [30103118235495263, 367107808185036,
  31458677296735292, 780765814847085, 36051268287856639])) (.s 0 (.w [55374793700156569, 3231399450039599,
  36188468870818431, 505775348776959, 29504983142842322, 29813057805925058]) (.w [456671599532986, 36186576937549823,
  55524791132554847, 30254715177461167])))) (.w [55626045899696058, 384966508675071, 30448164581453352]))) (.s 4 (.s 5
  (.w [343734822633471, 3743298637462909, 29753058208607456]) (.s 0 (.w [3391582822289733, 175784421490687,
  4503600408547214, 29529592297692014, 46043390178874480, 30134876358839699]) (.w [346320575916392, 8246337208319,
  3392130918028856, 66123806464223535, 65840896945930149, 40428081301788947, 30194807380650426]))) (.s 5 (.s 3 (.s 0
  (.w [67434628713678373, 47426614013728480, 349850856062975, 31398685112013704, 3396668889569683]) (.w
  [67387693792255513, 3676492753175157, 30458258800413841, 394106199080959])) (.w [37967515639268883,
  67290936713512052, 9232607677840619, 241961277587455, 3297852206957686])) (.w [55594955449897963, 30801169878091980,
  3315098039401514, 204096845905919]))))))
theorem root3 : check ⟨true, true, false, false, false⟩ start tree3 = true := by decide +kernel

def tree4 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 2 (.s 0 (.w [2897698872583341, 57984808086279018,
  65954412360879416, 1238118812352511]) (.w [1112296000147885, 57829639129056628, 66394286603952035,
  57935537064318497, 27218135467687935, 1197406027902510])) (.s 0 (.w [45428614903309719, 65975646742538071,
  2917627206284235, 58029268896702153, 1160946839977983]) (.w [65963213158523408, 1124594236784639]))) (.s 1 (.s 2 (.w
  [2683977833784077, 58043150595350387, 30306320359694434, 65848380584269820, 27277577815064575]) (.w
  [65697410121106069, 38203019450446073, 27238755097752314, 2714971276288365, 57933336661156691, 27459821867368447,
  1072132699599056])) (.s 0 (.w [2643853639923153, 65566288097812180, 58254531393979804, 29742410195154783,
  697516570883078, 1093876630683647]) (.w [705142245018504, 30202488732491953, 65834778128557276, 58197701299442663,
  1045635558014975])))) (.s 5 (.w [27505327931025742, 1900920845892108, 27619938248163327, 58453061935533159,
  30118441979648959, 2300181750069504, 29948509448800468, 65510295365095330]) (.w [30430155650518047,
  65449208416278331, 30007125852774273, 65196314319119290, 27931237477777407, 2319287421909079, 1773693851010311])))
  (.s 5 (.s 1 (.s 5 (.s 0 (.w [1098660984037249, 45054630338309790, 27343073793368508, 1297841054944094,
  2833790734145174, 58056207106998380, 2645704129561451, 45238237693739007]) (.w [1069139386376294, 57936842009550121,
  27263300380759721, 45206214417580031])) (.s 3 (.s 4 (.s 2 (.w [27320877213243171, 30396961035191354,
  10578542455172465, 58354999908794020, 45193457069133882, 27422094874640383]) (.w [65731830718176433,
  45156508767209405, 2488126412789158, 58390527450041915, 27491776424050687])) (.w [2626050072646525,
  22468382824407627, 27593785877157157, 36042540914311167])) (.s 4 (.s 2 (.w [58265870672560864, 27388559769993215,
  65858480433927707, 58290884012464846, 45244444201107378, 2630926723883830]) (.s 0 (.w [960488815870582,
  65467122743902951, 27621888851311983, 27405337513074953, 45404470107963391, 2675677641306758]) (.w
  [58269100432981380, 2489572545234944, 45243391654494207, 27428479225623466, 65729567177727380]))) (.w
  [45117772451020799, 38352893542442857, 2497691182675264])))) (.s 0 (.s 5 (.s 0 (.w [2671141909723396,
  45198994473737851, 38412961398410946, 38374475193514629, 55108148199194578, 1088624712045827, 1159709889396735]) (.w
  [58218522567970384, 45178654373686539, 2612450102473312, 820314805153961, 38324932304833855, 38536302671356842,
  1114423754227711])) (.s 4 (.w [45279086102604546, 626556713597327, 58181689278404742, 902149290590207,
  2608329284971756, 38435973292064235, 27522527557619346]) (.w [2381757930209536, 2745962519468467, 899263072567295,
  45096577889854396, 38678282308373864, 2568807511701538, 58477938410386032]))) (.s 4 (.s 2 (.w [1130039409389784,
  912938248437759, 36090395382051413, 27477697567401323, 10713238009562120, 58233299161297993]) (.w
  [45265142261194725, 58418977811248384, 2577187179645899, 65532819918401592, 906890934484991])) (.w
  [45152544506249215, 36256624930235866, 27699245108257184, 899434046867564, 58447702860287754])))) (.s 1 (.s 4 (.s 3
  (.s 5 (.s 2 (.w [58494225344189340, 27481743380447231, 30668748152200519, 65490557570191032, 10647346734662207,
  2373993595196125]) (.s 0 (.w [45514431889684600, 2287879335774374, 27635743727812607]) (.w [30608412514285821,
  27566130897879039, 22416637216770338, 2485520368777275, 45037089208794219, 65450365424811353, 27624887513288860])))
  (.w [30761999814340737, 45170229999149897, 65315030301783456, 27775062714719495, 2119239943061503])) (.w
  [65446018703296397, 2357696527335423])) (.s 3 (.s 0 (.w [45063758942306303, 27871261785760266, 797356714790628,
  2246456629347778]) (.w [22275556148222525, 45093995512070143, 65134591074628034, 30756227263124346,
  27713412545516828, 2224180323481654])) (.w [65063945769676160, 45066439001899007, 65655345744128481,
  2312979916927584]))) (.s 5 (.s 4 (.w [27695048636235775, 2477337147832799, 65292168360851134, 27468894213121204,
  58319333867244357, 30191215751231674, 22456151089208652]) (.w [22410040687581184, 28468418691156773,
  21881930725396021, 27785346028666879, 65128886868878632, 36050540925042914, 2262317406228675])) (.w
  [27771424029671723, 22034764458067779, 27947867591147519, 30468430627609858, 65203676757040005, 30295396225767631,
  2127300498360380]))))) (.s 4 (.s 5 (.s 5 (.s 0 (.s 0 (.w [2977826315453703, 1409166771579606, 3690854387886502,
  57294726687723179, 66111504879074103, 1079170662662143]) (.w [45443792040952111, 1210611887489575,
  57784835279841169, 2959686070324184, 66100169924196578, 1050652079816703])) (.w [879607228970625, 57701965425006339,
  45427862296058910, 1193588591427583, 66041837124435196])) (.s 0 (.s 4 (.s 0 (.w [1095108496647523,
  27481380860254701, 46492539420929694, 29567049907988064, 2754018334419693, 966264562384895, 65917584759702837]) (.w
  [2812279902622021, 29597350435050190, 862498152513535, 65928033094942850])) (.w [29722690644639663,
  58086649812257272, 946335914131455, 2819778310838302, 825073214219257, 65867418095740460])) (.w [58026256381202680,
  464365169120119, 65882393138954239]))) (.s 5 (.s 3 (.s 0 (.w [2414617857322143, 29739524629690467,
  29587516191736266, 2601629217200962, 806079462113279, 65644749877373546]) (.w [37353177679798605, 2414852390628759,
  383631009430538, 58250892103105462, 65652732647702527])) (.s 4 (.s 5 (.s 3 (.s 0 (.w [2622072533793400,
  29797799571320465, 37387313733838121, 709251620475757, 65751759063579483, 63126604682887167, 65831412791194557]) (.w
  [65834426944192511])) (.w [2759575620294629, 65795398545764335, 37525853058733695, 37401817994643651,
  702160684798052, 63157528447418367, 65878000078274022])) (.w [63103789816610815, 2500026365913792,
  46243269744299308, 27713489909372852, 731496234353351, 65671434056998504, 37368917197623126, 65769078770212002]))
  (.s 5 (.s 0 (.w [729251087122431, 65750458191149088, 37313790596310730, 2542701462750476, 2754003008178325,
  63138582383205021]) (.w [58241131267793126, 517045342961663, 2782659697242801, 65782829106565402])) (.w
  [2506350582824641, 37396763755731770, 46277759207189431, 2603919275337266, 27701851864432639, 606066507395935,
  65677760008127430])))) (.s 3 (.w [37560651966436670, 28082809467307248, 2362025854369791, 65508001822008408]) (.w
  [2223843829376380, 27819098860319111, 2449170631272903, 37265187935253164, 27982296048992255, 546465872129776,
  65605676270725976])))) (.s 5 (.s 4 (.s 5 (.s 1 (.w [38206178500107737, 66338417111894725, 885035005536262,
  45300909856522239, 38174041856218049, 66246194569603658, 3102007351526039]) (.w [38190195113653097, 859749373444095,
  873775023730186, 3081665374026925, 45293614645737470, 66531105963824462])) (.w [38330311945593123, 695028787707903,
  853272640512243, 2678418585746648, 2947391585809241, 65766134174105523, 58063629034566859])) (.s 3 (.s 1 (.w
  [65760073157585649, 45261464876875775, 66515988661820877, 2678353639255928]) (.w [66395044206308903,
  45240699700304421, 58061570058077831, 28554488086338804, 38345880335548415, 2786577684499861, 2699609042591541]))
  (.w [28346971713067902, 2832427720794144, 38181952257088694, 515877111857151, 66213487914891506, 66674799836149834,
  58074348889081901]))) (.s 5 (.s 0 (.w [22405985402712537, 65247913637485694, 566798244118527, 2565384715703509]) (.w
  [37602825431480654, 300615303739133, 58245117508686775, 65489538232974811, 65792785294193766, 419257527566335,
  2555559674407368])) (.s 3 (.w [65340952381751295, 37707691411584927, 28172118842316722, 2347866934915675]) (.w
  [37378530054761977, 37270033543537744, 281829547476522, 65606289560256050, 2407741539475882,
  28014250605674495])))))) (.s 3 (.s 4 (.s 5 (.s 5 (.s 0 (.w [3184945859200037, 65836697748422598, 29396069197058938,
  45408964666191173, 45184162046173375, 823062672182795, 1059173294931967]) (.w [65837521523533428, 29457845778708507,
  45219683435020287, 1021420589035110])) (.s 2 (.w [65511593255794661, 55456484402628687, 29229280238859681,
  2938654559234591, 27460926668485403, 950046765875199]) (.w [27403033893105678, 3182883282407199, 65342608893479424,
  65607523380791461, 820922869088255, 45041050444520107, 29649717837724338]))) (.w [27857710582081094,
  27618220261244927, 65166419839098546, 29801171074108525, 1432333384628395, 65353133218068381])) (.s 5 (.s 4 (.s 5
  (.s 0 (.w [54971808382291976, 29230796977558604, 55087396813548250, 38315442898668006, 878509790593023,
  2961608765367857, 45213153259379246]) (.w [829882392011791, 45185736013512703])) (.s 0 (.s 0 (.w [55218712138193288,
  55268948013933136, 2689894573395179, 817899212111871, 2751667407885910, 27573487180091729, 29745570645434809,
  45167821346841134]) (.w [29802675381179983, 679085869105151, 2561590873113950, 45395221274529797, 65640226239157095,
  2753111266228943, 45151940957263369])) (.w [2703289943795035, 654896613294079, 58523568057514891, 65646689394057316,
  45123669662507909]))) (.s 5 (.w [781973536402136, 55193232876400595, 38414677063619397, 29150738729162724,
  2885669135687205, 45117978609451007]) (.s 3 (.w [2579876369746051, 28048886116662222, 38650792488299768,
  699210534778084, 27761638413024489, 38798742728763887, 36065699377971199]) (.s 0 (.w [2670726123797936,
  38707207420805779, 29589646529753344, 38617675928157772, 612223312473663, 697759609566638, 36044258901229567]) (.w
  [2707137115506484, 58515390972993620, 431367554617819, 65874490987048333, 45047472426319871]))))) (.s 2 (.s 1 (.s 0
  (.w [27876674213249023, 2498025718393504, 45381961177365212, 2123775714480918, 45125107621544179,
  65612607170301855]) (.w [65694516315272114, 36109972419852439, 27785810223844580, 45145466400145407,
  2342243286019362, 65279530086565051])) (.s 4 (.w [27732643514161428, 2390958830948648, 45171521100424846,
  27901137115278489, 2613335651828328, 634280770273279, 38725009571908583, 65212266917175484]) (.s 5 (.s 0 (.w
  [38955767116419649, 639434731028479, 27940330227331534, 317314966200454, 21988445896177418, 64932555938245278,
  36066223924284049, 2355999724206896]) (.w [2398727331923883, 452158103328617, 27972585504022745, 36123011421569023,
  22153716649955110, 22475942152903555, 65283854534836462])) (.w [65279595224274372, 64827768650341953,
  28004011403640831, 36250451536537483, 21933402379317522, 403087920373280, 2162891916912681])))) (.s 4 (.s 1 (.w
  [36095180033490943, 27703746151329464, 2776682555023492, 65190966017475667]) (.w [2555132159477665,
  29848167618364994, 523917290635263, 27832029624018146, 36137653546585413, 64792309278555763, 2744933184125098,
  64959091917094223])) (.s 5 (.s 0 (.w [38840798403865560, 291442942700051, 29879779745144691, 65029036141211491,
  45062934308585471, 28099363002259619, 437096903345986, 2491915094438774]) (.w [253219044584885, 65355387199233684,
  36108992648314879])) (.w [2530051148400365, 45667188976428215, 181293853314055, 28046480040263679,
  36420759691194065, 65043700180104651])))))) (.s 4 (.s 5 (.s 1 (.w [29222753959787796, 3268851754332102,
  45402149946856752, 3192570584143943, 65491942759573645, 1033747088539647, 65644351989440563]) (.s 0 (.w
  [958911578374143, 2864709864493583, 65345355113793958, 3085645141812474, 29357103299752044, 65516053241392535,
  794603449330644]) (.w [913297319627132, 29453930889657374, 3362238696410209, 647406190329855, 45338538380008279,
  65740771358817696]))) (.w [28253822922946691, 65152596346233291, 483785116221439, 65517795725091745])) (.s 5 (.s 5
  (.s 4 (.s 0 (.s 0 (.w [38289129012914251, 28765844742800338, 2960163932253166, 45329350487717651, 66866181172612947,
  847311148154879, 3156289127093086]) (.w [45293556872511487, 28674374701571597, 763746544593238, 2826501728902458,
  57856920718067306, 38254973655808602, 3149005352589186])) (.w [696039865171962, 38377766548735006,
  65789073177536344, 177923539688055, 57852591574332725, 2932741509150610, 45256448355074047])) (.s 3 (.s 0 (.w
  [38362527910930962, 58120460126805073, 28759536501817009, 38238405053469203, 2987518169513590, 578138217997191,
  66406105291623884, 45177627115257855]) (.w [28706747578503154, 38383747460279792, 2788225089939255,
  66376349905664813, 599277278897781, 45146153594912767])) (.s 0 (.w [3145433224710475, 66299320262832841,
  557778162721619, 28561807396306943]) (.w [3096569323621363, 411973263032319, 45106065164355894, 28871557365664602,
  66365290552962075])))) (.s 4 (.s 0 (.w [45419246580719236, 2668727204791856, 723478651076607, 65509865167271579,
  45277845845899526, 2977478813326134]) (.w [38424772407113095, 776539572993408, 449974254986137, 66151979740997313,
  45160722123980799, 58016418272870267, 65705102906599912])) (.s 3 (.s 0 (.w [58465294116878938, 38429249967955548,
  66138306078275647, 475882376396799, 38592656418355402, 28920876455420225, 45071592922224533, 2779788810612221]) (.w
  [66380953946318616, 2776409673779810, 28817307759017043, 528834079391956, 45088154356547583, 58398774225270206,
  260808680822883])) (.w [2858597837622957, 66356009019501458, 433826056634367])))) (.s 0 (.w [65042782056460153,
  2537549374803039, 22481439456246953, 65442462653842110, 437536908378111, 28084233868375732]) (.w [21800429381409815,
  28276624834534457, 2421479109031456, 407781374951423, 65438959091216194])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [690659810172375, 29749565974855894, 58242505707413929, 38241912953956620, 2624329434115044, 1008595760054271]) (.s
  5 (.s 0 (.w [29754642818191635, 27686183823736831, 2079182900994832, 27787894375471872, 65574539514593194,
  29981014600865069]) (.w [38326590809214243, 65425669965608908, 30028281029853183])) (.s 4 (.w [1741763857350655,
  27882939701091403, 65487621620287539, 30074208499176766]) (.w [27664002352318713, 2162671749718193,
  1752092083827270, 38103781801374852, 28041463518461951, 65329023252724599, 45978458299685665, 30234110644577889]))))
  (.s 5 (.w [38632101448567729, 22275555927396885, 2440444436238810, 792767862971497, 1046185313828863,
  30371948062560915, 27622146986599692, 38435378179208073]) (.s 5 (.s 0 (.s 0 (.w [617598312420793, 30162834413527618,
  449150499946495, 2297928438266644, 29957643679817070, 27883177230288155, 38653613706359904]) (.w [617458442489187,
  30384111157486425, 22388736864210003, 476707010117631, 30033917720413420, 2247552223345194, 38624815351187408])) (.w
  [2214076264576547, 22076750861614503, 30397787910511386, 638031529288136, 65431319118210760, 321332273217535,
  58509961989509384])) (.s 0 (.s 4 (.w [311158288875809, 65261522394649716, 27987037692887039, 2207212148515998,
  28066870838525121, 30399718928905610]) (.w [106309030510591, 38873716228808081, 27942542674343220,
  30509594227304437, 2100977816281643])) (.s 4 (.w [65322619489005558, 22007069483787827, 239212498518015,
  28084365661508265, 45812324829091853, 30968363541490728, 2159039518978584, 30456820375222334]) (.w [46248207843327,
  30677407572872381, 28109947935909151, 22006797242775298])))))) (.s 4 (.s 5 (.s 4 (.w [65907752218517277,
  29699666617587361, 37510335684118867, 2719780629892909, 29578589573172109, 63201459227147996, 916717819658239]) (.w
  [29628408134712420, 38142338046426746, 37687622838983755, 29954545557847246, 2847874775868044, 58225394233875682,
  788212398161919])) (.s 5 (.s 4 (.s 5 (.s 0 (.s 4 (.w [27729009625735852, 29787493128689443, 63169554355847167,
  779785996643411, 65715412027451882, 29629094078274948]) (.s 0 (.w [65703175686446511, 63137939066941457,
  2612235548677229, 774537222291455, 27738030129203869, 29688615936834868]) (.w [66045258746421649, 46167545997523485,
  37368283052703870, 63162162205847107, 711521462124543, 29726132806650737]))) (.w [29881778429280511,
  46513678063048189, 588582318243839, 65809702676808250])) (.s 3 (.w [27795949867014005, 2577532860024719,
  37413980121857727, 54085045689778175, 65756847825706000, 65488983775204449, 29815327828342004]) (.w
  [63102071829692415, 701790405454257, 65692254201291189, 29861568741139753, 2534171416496917, 37297226633167727,
  46308417002349424]))) (.s 0 (.s 0 (.s 5 (.w [46350420675960208, 29940806706856861, 46090844753115778,
  29676993129413319, 2527923963850022, 65608821887991131, 27688657301776403, 629058090041343]) (.s 2 (.w
  [2426840106468333, 37352763408027092, 46192130825787574, 65658642559850777, 686894843713478, 27696285586817023,
  27893415833522125, 30023276493999691]) (.w [28016618079004527, 2018431371613248, 46180028014176392,
  30022104700651864, 2409378173177457, 27638355067928575, 65486984363651059, 538662372642309]))) (.s 4 (.s 5 (.w
  [46329442702718858, 29966437734851500, 37316673994944630, 2086121093458042, 2493284789388405, 65696096024137104,
  644932289167359]) (.s 2 (.w [27863100335635690, 65660023682605167, 37482044807061932, 27755246897856511,
  762261932425132, 37345670224966682, 46175196565607833, 29999501610837622]) (.w [46196087496347693,
  27738273187102719, 30030281328610321, 65539149775669783, 550219889700235]))) (.w [27782761248308208,
  65585186299799491, 2580560053831848, 30094395091761623, 46170492277217600, 37503589456387694, 534156492668927])))
  (.w [30154663676223461, 65463552813759057, 37534810101041094, 2354543677285889, 58327511329021491, 689517982742150,
  65671841555089035, 536630393831423]))) (.s 4 (.s 2 (.w [46203361138717281, 65492967859765330, 2151202537009389,
  65564979888755893, 37396675889610145, 30081402631042179, 54096590561869823]) (.w [54161489675339022,
  65292368564839961, 37553619239437616, 65569380882607646, 27701854850581761, 29999695199582100, 46161483863687167]))
  (.s 4 (.s 3 (.s 2 (.s 0 (.w [27840043082335550, 2356942988470835, 2160891422833689, 46067200741605375,
  65511451268840472, 54180587531206051, 37465544027604560, 30101612307480424]) (.w [37442481864070465,
  65634054089617159, 45994352693093529, 27995284030095359, 30170748772045850])) (.w [65426598705957547,
  2322239439495815, 54139557177707136, 37737665708720510, 30098038630786684, 54252905956679304, 27837985147846655,
  46067745903546733])) (.s 0 (.w [37586409369816647, 37435976922138430, 2437137738145953, 27859693689122902,
  46155642708164607, 65519351045888519, 30097210385941903, 54153082494795409]) (.w [46288229782989243,
  65577968017997072, 377957122047999, 37495524193584900]))) (.s 0 (.s 2 (.w [2203558859504201, 65405414426430670,
  30266468019446548, 27870214582435839, 37612662054391292, 2321690003569139, 46028467217665428, 46109130605649078])
  (.w [28046005520162102, 46029589041859349, 37846772864099999, 27864854463250431, 37636909041468479,
  65373805945774964, 30006154498504146, 30347624091441574, 418227449908261])) (.w [37538426756907754,
  37627042400558556, 65360626520990145, 30288934729156616, 27998207500987430, 475195181629439, 45999719861627270,
  30399990713219701])))))) (.s 5 (.w [2752839978902906, 57877261521148996, 28449530658845029, 66993106065067420,
  576762568245247, 38163430974709710, 38266949690668108]) (.s 0 (.s 5 (.s 0 (.w [38732153932002681, 558281570756732,
  2618284316598228, 27908935350273777, 30005127216383892, 38576024611510714, 2464288095605932, 395824185999359]) (.w
  [2622405458831155, 30182282917036806, 38630449327561660, 646331770272900, 29920805052663698, 58530646152491613,
  2288369670043294, 379262792105983])) (.s 4 (.s 2 (.w [517995024763195, 30499978531162752, 30732174672141591,
  46058219741167121, 27969239348412415, 37746400028564856, 2402937406759930]) (.w [30411670172457610,
  2221098657242146, 45958180808914728, 30257531703208627, 65323844087720419, 377269927280639, 28001633261611591,
  28097094901786644])) (.w [110740004483933, 2182543264043918, 38851108151695754, 30420741958104721,
  28187148809142271]))) (.s 5 (.w [2068115579109233, 29984852028681365, 37438921599687384, 30640709380170480,
  65075696564981385, 58507556756410519, 354386341527551]) (.s 4 (.s 4 (.s 4 (.w [37745221704707884, 22509408209995589,
  65228390346244867, 30396486265964233, 37871237293275154, 65324955771649190, 2306986720502710, 28011968732789848,
  321538431647743]) (.w [37879206792848662, 37775104807251566, 2310149115013508, 30458259932782624, 27989817530622790,
  22485906216848826, 65304680693891007, 30574053607787884, 286491498512383])) (.w [2202534124879751,
  37723425218007809, 22315550806168902, 22074345227014133, 65159952431567334, 28048764871711996, 30522238833468618,
  237975547936767])) (.w [30433589934840111, 22125885324340266, 27859292523455030, 2172638997537724,
  162246684573695]))))))) (.s 3 (.s 4 (.s 5 (.w [38100907753995515, 449425377853439, 976085594936452,
  29585958543959185]) (.s 4 (.w [27845556709285481, 1788908508210309, 45961343878663687, 65450575126817612,
  1218052725145599, 29797540919440905]) (.s 0 (.w [27905811271385087, 697109456681397, 65371674960981843,
  45895093029416084, 65274572564087190, 29925349953278395]) (.w [65239934750949375, 28093165424438034,
  29976100015812842])))) (.s 5 (.s 2 (.s 3 (.w [55348542532542292, 38550803220727524, 38823963532002025,
  27977421373126460, 45070664663262555, 731999866191871]) (.w [38297295915497031, 45132825390846900, 392251948089589,
  38664269052903945, 683621354569727, 29244140098021077])) (.s 3 (.w [29390989716634441, 29584150677988591,
  36054076441713564, 38871656539076210, 55374238633048408, 657782831316991]) (.w [2663635839203542, 29208875699217483,
  36033843796066425, 55322202957590806, 38729616267821913, 567004402548735, 29352510468913320]))) (.s 5 (.s 0 (.s 5
  (.s 0 (.w [2558909580088184, 29767567574200457, 38893371930057390, 2475768922773130, 55490370993852178,
  534981126389759, 27911276562661449, 484390308238265]) (.w [36128788043649903, 29789344917008229, 38661579102663496,
  2362444371627063, 465093418549247])) (.w [28012140083113662, 27853930757858234, 2292897427493303, 2138833132416883,
  29964444789415206, 36315426028342618, 38841211592257932, 391494858964991])) (.w [22004663992504097,
  36153872862369363, 2123297076852658, 22463160098019753, 29988769106839229, 64886306480384705, 397679611871231])) (.s
  4 (.w [38757788427937349, 65255754640043745, 45798720804625697, 30320274857699808, 216469939942719,
  28175947534434303, 339798132514194]) (.w [28009991314422728, 2266578379489792, 39013425850599740, 64832236371535847,
  30317109843839588, 28135919924174881, 65021888821768826, 208082575556607]))))) (.s 4 (.s 5 (.w [38289808315931388,
  37915354803126840, 999327898966650, 542265390923775, 29375872969307646]) (.s 4 (.s 2 (.w [46025945996322113,
  46153855478104387, 54211082224890529, 29549732937940291, 680047941779455, 28351575729141495, 65602518283875273]) (.w
  [65412775525017003, 28164626688011227, 28753488345918918, 229797930205183, 29567527846580614])) (.s 1 (.w
  [28091010261188607, 65372719835279144, 29851126408180218, 46016596123715519, 570005349105651, 512141999347167,
  29789213485679118]) (.w [28140872969220406, 29729289906123471, 46026857324744471, 30004851694756566,
  573326594408447, 65272518699816187, 360331862818546])))) (.s 5 (.s 0 (.w [694709659840130, 28922525012869750,
  2646597862970803, 38472814741856445, 29162705077199300, 587345367662591]) (.w [38355923399340195, 45057383170793974,
  29327966609920840, 28747903032810665, 29038860705486354, 444821172912127])) (.s 5 (.w [29696642063794257,
  506031055341781, 27924586668349140, 2448480755774165, 38654363267101736, 306007829905407]) (.w [28172955380458367,
  65237187738347522, 45903319255145715, 291301861883903, 30017355115958912, 200395152240571])))))))
theorem root4 : check ⟨false, false, true, false, false⟩ start tree4 = true := by decide +kernel

def tree5 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.s 4 (.s 0 (.w [1052990661484775, 1272971218460665,
  65910362653552408, 29633704318071346, 45896825326862333, 57719069078887724, 27165702506938367]) (.w
  [29835128968805644, 29588828474955532, 18032744634724875, 1317764685889535, 45641118640665649, 66017093634518904]))
  (.s 1 (.s 5 (.s 4 (.s 2 (.s 2 (.w [3172233348442801, 27078426043273625, 66326803842615425, 45592186245498829,
  27133747950256127]) (.w [66376418745673574, 27052476621839151, 3070183104646142, 45635956474073683,
  27158899278741503])) (.w [45513172930942969, 3067987096906063, 27181626044819737, 66330310898636181,
  1166650556547071])) (.s 3 (.w [45390269748373004, 27255587582509055]) (.s 1 (.w [27146652306406368,
  66059898011975877, 57609393390199342, 2900584404079236, 45470578244583423, 27236103412068573]) (.w
  [27111123336873680, 66082161691198996, 2979816886432335, 3176352537402429, 29875314125177844, 45527065654460415]))))
  (.s 3 (.w [45600693756547670, 30259797962592618, 27337982235115519]) (.s 1 (.w [45309723231838921,
  65957781316595652, 2899828032093007, 65661804304305067, 27334340102848511]) (.w [29998874051453233,
  45509679626846207, 45318570898490563, 27174195796787966, 2915153756665784, 66009803230712335, 27317595713455351]))))
  (.s 3 (.w [1214225592579131, 55008103215336771, 45724466652250539, 45380454230923696, 30174453515011217,
  27273454646460415]) (.s 4 (.s 0 (.w [18024396389618501, 27194442125379661, 46058959874526663, 3611002769403481,
  3091759279704377, 54811759105360281, 45749648039608319, 29851541057036156]) (.s 3 (.w [1237706495492095,
  45403755654852014, 45875924352389842, 55047261126833881, 29933807342236242]) (.w [29835872099297281,
  3148453139173154, 27081544023426887, 66410915802630981, 29739248063233857, 45697696115195903]))) (.s 0 (.w
  [29828448832883911, 30327761591729275, 3077398350257418, 27248740868191512, 45667322106478591, 18046428911625562,
  54828606343099761]) (.w [54920263815848032, 66455926220752239, 27128954957410578, 3029981883278503,
  45674783881010604, 45597022081777663, 29999287808468363])))))) (.s 5 (.s 1 (.s 5 (.s 1 (.s 2 (.w [66560655954525700,
  45362973282099515, 57764424576823912, 45444062461618860, 27145498980777983, 57704707150031007]) (.w
  [45478226499361381, 2888555501914182, 66170127648805267, 1167750068174847])) (.s 3 (.w [45329772036751359,
  10400867267939128, 30295738980544353, 1168019961010321]) (.s 4 (.w [27040770498232319, 66105805132928915]) (.s 4 (.s
  3 (.w [45458137804453522, 29934962095992245, 10315255693167140, 1186166887940095]) (.w [45557013063659352,
  57674813837989449, 10263951495510129, 3172986502154565, 27051147139219455, 66256230119934830])) (.s 3 (.w
  [65980457574995363, 27101283275913925, 10372394608875021, 3056713276184326, 45431133264936959]) (.s 0 (.w
  [29939706064918824, 57717558451108777, 27113698975435759, 66279387138296931, 3097049625550718, 45515520782368767])
  (.w [10345999379296169, 57752192404772166, 66103464743319996, 45493667988766719]))))))) (.s 2 (.s 1 (.s 2 (.w
  [27212341120977953, 10425298624456487, 57926947121450375, 66426722353113748, 45284768145856165, 27134572583976959])
  (.w [66060720812448176, 66409132239763976, 45325427908026685, 2881753960739564, 57814589674234223,
  27294938975651217, 27220746807803903])) (.s 3 (.w [10449697745944425, 45335224317884691, 27161441899380735]) (.s 4
  (.w [27078566210437119, 66079347946968034]) (.s 3 (.s 0 (.w [10355484039484961, 30037974153234716,
  45451611669004287, 57961924120800689, 66032890285541718, 27165823986533461]) (.w [65849273075517451,
  57998207882984456, 45400896695173119, 10386718331383829])) (.s 4 (.w [29959361369436502, 27149759588335615,
  66049940642103464]) (.s 0 (.w [45481298482954239, 57848399962390142, 29928848970548903, 27165995050508817,
  3002561116218308, 66126899559371853]) (.w [30159054505887610, 10328574474174136, 57978073842157502,
  45387633836163071, 66099962915560942]))))))) (.w [27344098268545023, 45458191802954716, 66680776274418789,
  66266608165648097]))) (.s 3 (.w [10032222809588615, 45382479875407871, 66000797895677419, 10422509320125573,
  30120919277479644, 1105550941135525]) (.s 4 (.w [29961785801630672, 27053552320905215, 1168153827135857,
  66152689142196404]) (.s 4 (.s 3 (.w [29774299822509452, 30139126843769890, 10232545973774392, 27095987284496464,
  45460751359410175, 57690069532388270, 38089561879816918, 66178919478866138]) (.w [45625540664623103,
  29997429922008378, 66297048831532840, 27062420828067725, 10240027719392006, 66479496755483190])) (.s 3 (.w
  [65935583880297201, 30132188124232737, 10289988216299945, 27197382942589662, 45494904939347967]) (.s 0 (.w
  [29956816212348727, 38097049687702211, 66330101484261562, 10317277581994673, 3072861971248751, 45602725798346751])
  (.w [30086627015751122, 2990466625943251, 45388802067267583, 38094516754487715, 10239088336690967,
  66228949148438709]))))))) (.s 1 (.s 2 (.s 1 (.s 5 (.w [66137141337278696, 30262889729725771, 27317017620567597,
  57900902385339721, 10512300778496484, 2865740472132972, 27260191787450367]) (.w [30363499417025482,
  58018961471632475, 29781923403684238, 27389040806330367, 65756031655038087])) (.s 2 (.s 3 (.w [27255513850666192,
  10479101726949375]) (.s 3 (.w [27236762959201627, 27203704377573375, 2846292722954498, 57998620640483001,
  45400330773212216, 66107181412678713, 30108003423164663]) (.w [45446114110865407, 10420079169255464,
  29905006443676132, 66186770417980473, 2918617399516239, 65877183678300078]))) (.s 3 (.w [30352913025893605,
  65877514279943043, 27254556790358015]) (.s 3 (.w [45384456337321015, 65887410579486251, 2879966219946189,
  27213393823793151, 57997245889504969, 30143735588079030, 66113777495487613]) (.w [45503013837602815,
  10454850654222787, 29979017548083080, 66131249757956622, 2920269509664399, 65873540885518194]))))) (.w
  [2850966319194392, 66091168351115694, 27312212431339519, 30273954939497493, 45499137448388541])) (.s 3 (.w
  [10523507701277450, 38251737491947844, 45335956789657599, 65965964224287800, 996083163034483, 30116530873824240])
  (.w [45478468365771083, 30215409430055638, 2915634152394334, 27226413879420608, 45359321411747839,
  66327841846963487, 29970156447212335, 66106557677920087]))))) (.s 1 (.w [45904203013742807, 45970610572554096,
  2361201570579649, 2151131855541990, 30254029385744156, 27397149704585215, 65538258704347652]) (.w
  [46116037833095347, 1639855374912312, 27498167335387135, 45888971828920418, 65809557369500871, 30264408427743345])))
  (.s 5 (.s 3 (.s 4 (.s 0 (.s 1 (.w [30300205383510108, 45281393525129215, 2555475355729203, 31159747297797103,
  27379466416909028]) (.w [45428850836060525, 67386937391379315, 27137613242082318, 30411878550169748,
  55150747335000063])) (.s 4 (.w [30513580130780102, 65681939264168069, 10645957153335198, 38384295058051651,
  27363916321595002, 58283118527382042, 45279057062920191]) (.w [27536529073978839, 38622272778489676,
  2544614274956833, 30492621334454475, 45386565486196587, 58401453692867108, 45200510701010943]))) (.s 0 (.w
  [45152681945202687, 30812096562797761, 27594314620855044, 2513353532451834, 55249531934016330]) (.w
  [38827879940712891, 2238954172233980, 31268667708765134, 38539329430211046, 30462452091180376, 27560294519739429,
  45114336477183999]))) (.s 1 (.s 0 (.s 2 (.w [45288266470595031, 30305977154370294, 27354545959916368,
  27295934531555106, 2616844705055668, 45406188094881791, 2713388768795631]) (.w [45377463353606143,
  45433873442084680, 2662337803008032, 30349133475397479, 27346592297624027, 2577123193206297])) (.s 4 (.s 3 (.s 5 (.w
  [30146548589228603, 57939384093097664, 10410039522114257, 45306888450998271]) (.s 0 (.s 1 (.w [2612509585897997,
  58220927747435476, 30289348351657319, 65924518646048042, 65840888690436553, 2709061172442211, 27350582135206920,
  45290876812918783]) (.w [30449188691111177, 30241725015327899, 58290952700487007, 2739642398392879,
  27353114563911841, 66033371863044229, 45337125020762111])) (.s 1 (.w [30367207958005871, 10597093290715683,
  27321290812972593, 65957091274655603, 58165333611567010, 65827283622350336, 58256868042697340, 45261602315829247])
  (.w [30499010899104943, 30290927899230719, 58186018476154699, 27381550861577086, 65732997990659399,
  65981832401478005, 10690346356447540, 45305995097800703])))) (.s 5 (.w [2870071931849285, 58002743262373119,
  10414304967950727, 38092860058076937, 45365437445177343]) (.w [45435737469878271, 66277531866061026,
  30151016672328635, 57994360076899867, 2735728016730273, 65943351003588832]))) (.w [30312986628673130,
  65920739446163216, 38459137138586726, 38158552229748893, 2544758683294672, 45663818494183280, 45173916263514111])))
  (.s 4 (.s 0 (.w [38411715814337854, 45603519891574480, 45501570728591359, 27339702662618762, 30202623309329985,
  30411257123370678, 2879352853445971, 55063640351260679]) (.s 5 (.w [38230509525490562, 30231692620014648,
  10449897262191991, 2972669367366088, 45402752121044991]) (.w [38351378135475202, 45355153282570883,
  2885740512630845, 30299040514485431, 45418007844880383, 66222488990997874, 2805542507927617, 38425326760596569])))
  (.w [38563460872639004, 45227242577461247, 67169509180577543, 2647633360725683, 30604769338818288,
  55160792417177288])))) (.s 3 (.s 4 (.s 0 (.w [27618542346111814, 45249254238684418, 45449756243132415,
  30382534220180613, 2585301750016262, 55262502058536579, 30571027459521412]) (.s 0 (.w [30446717690321665,
  27520674979495599, 45429740615861932, 65718844605492579, 2483183734973974, 45184636501884927, 38652990731757157,
  30618651026990085]) (.w [2467789903163294, 27528149539159266, 38650378781410125, 45320594533233184,
  30323638172548385, 45134196405960703, 65730738266506931, 30644560953485113]))) (.s 0 (.w [45152613225725951,
  30885420544181602, 55348010455392907, 2336201934256634]) (.w [36060889014599679, 2377977402410006,
  45410294514896945, 10886058880271346, 38758545469942753, 30827833912576318]))) (.s 1 (.s 0 (.w [45282197068766397,
  30260004898742570, 45600732933521407, 2636423286476279, 55321654853946741, 27509179974060387, 2418872582622042]) (.w
  [30451802182552571, 45212948926300159, 65589799222901626, 45637437963347366, 65924523317720695, 2403693854763029]))
  (.s 4 (.w [2726177421109689, 45532631932076031, 27478789646356863, 55224695370741254, 45743332968295797,
  38719512092371013, 65709291776002473, 30369064353623739]) (.w [65723794197976716, 30923766160480244,
  45606299211137023, 45344931630289204, 38786669288334168, 2402394151432463])))))) (.s 4 (.s 5 (.s 1 (.s 0 (.w
  [3004782769270358, 45510146775110566, 1326492059435007, 66270121572371952, 3128596812491087, 66047122614571062]) (.w
  [57743746962378536, 66465756578449663, 3207180122594668, 66043815189807103])) (.s 0 (.s 4 (.w [46204261549642145,
  3333658494102115, 27061936097067007, 66318837376215914, 29664851924743025, 54720263552905590, 66139687668774625])
  (.s 1 (.w [3148801196998636, 27041337911687607, 54774714408755424, 29725917955982138, 29861982372334931,
  66549660779540076, 45805035937857535, 66329483416003516]) (.s 3 (.w [3148804253336586, 66533651743129432,
  29779877160795103, 45710340498915327, 54739716522566288, 29955851020213475, 45925216938263166]) (.w
  [3641731050888322, 2948058807065041, 66279797872918527])))) (.s 5 (.w [29793683184053165, 66672397172662876,
  3129008419645686, 38139518430608414, 45624716030902271, 66449604400363789]) (.w [3220693515139407,
  30047427761761232, 66043883909283839])))) (.w [65827352801589265, 66823712811082716, 2683985671323479,
  30424242971415935, 46121970164563967])) (.s 5 (.s 5 (.w [3252566513869717, 54872584226282647, 45499371705335807,
  2897699414846982, 38286183461868486, 29990554475508404, 66360546638056855, 66663665740996784]) (.w
  [66012367839690382, 38430291097249044, 54974413157695487, 30023890971958816, 3034256162113186, 66278773012415815,
  2866442158366963])) (.s 5 (.w [65981697189133198, 31007259182489443, 38719167204456564, 66109790228623293,
  229319581314481, 46064383243059199, 2680899315208792]) (.w [30565117642108200, 66066770439259348, 45972505302663167,
  67211978073209232, 2525588606041934]))))) (.s 3 (.s 4 (.s 5 (.s 3 (.s 4 (.w [45304473476983252, 1112003245534184,
  27218410345594879, 29888168709821967, 65977987811956829, 29707855249900739]) (.w [45557577102131199,
  30035155834566828, 978948562507153, 27439868725452471, 29900813380340461, 65558862961419468, 45303699627477261]))
  (.s 4 (.w [27227893633384447, 54886442092386168, 1215566951707480, 29573058321436642, 45400471689402971,
  65800778619025565]) (.s 1 (.w [29817795517101664, 27354076024089861, 65674454231388195, 46319676605868207,
  45405432180637695]) (.w [27332838571220221, 29723859871061476, 46206161789232574, 65602571945801834,
  55174958840463849, 45508511395741695])))) (.s 4 (.w [39771467427532352, 40076031200491621, 27426011884814335,
  45896326154776890, 29920539754251705, 65520132918836417]) (.w [45734229921249011, 30233554049770726,
  2942639906908997, 45950530532372441, 27533695304859647, 65652803251877046, 29960318853237681, 65410029712816016])))
  (.s 5 (.s 1 (.s 0 (.w [27509606015631621, 45596424711343479, 2871171763909785, 65671841174434452, 55358647261865168,
  45205046186475519]) (.w [65696167410508075, 45175153214095359])) (.s 0 (.w [45298622233536666, 2884363452208172,
  65499701462445601, 45779276967966555, 30205854131436954, 55239258021036031]) (.w [29925410616457181,
  45367155432095743, 30116930577790180, 38796683638951227, 55298247483928719, 65863843671486430, 45222801650566636])))
  (.s 3 (.s 4 (.s 0 (.w [27707120138793683, 30314707266530391, 30110744764212420, 45244317109400408,
  55452516355756730, 2639174893738265, 45547337900097535]) (.w [30619269405766428, 45043501123041240,
  65334080982864541, 45472364950978559])) (.w [45309499791114239, 30652117009136412, 2397691799362547,
  55501495926357781, 27812499369827974, 39108530753508328, 2320521206113648, 55546508844126063])) (.s 4 (.w
  [30128063052787828, 2784722294707907, 1900162281118780, 55295357556004893, 38850763327738038, 45468310501851135,
  65498874848567558, 45662263812434489]) (.s 2 (.w [39095269648259288, 55326062896390346, 45197024378008768,
  38672298344866932, 65723997940775227, 2544207064380787, 45579842212593663]) (.w [33860759498727, 55347098455929998,
  55524861855275673, 45197172164337395, 30225093888916393, 30674519034225404, 45418763759124479,
  2575886857778601])))))) (.s 4 (.s 5 (.w [54858493238581196, 2969849822050497, 45994449931333003, 3497412666603169,
  29564290730419136, 45705323977113599, 65901025881038300]) (.w [29906030872389557, 3580355969691417,
  46050227030851583, 65161117358192116, 65619484012592954])) (.s 5 (.s 5 (.w [66736853325371061, 65892780538396757,
  55081600902319648, 45202633162941176, 45461850871037951, 3210308984734505]) (.s 0 (.w [66247362912287945,
  65869900940466486, 226235538389591, 55162979401859071, 3041055207970331]) (.w [55265476760129506, 29607583535498175,
  29903488673488390, 3032945440193377, 2854132641749942, 45268749141409791, 66008449950642963]))) (.s 5 (.s 4 (.w
  [2764193060227872, 256048770318335, 45829561374988556, 38695732727965068, 65836565938054096, 65645388458679821]) (.w
  [65746402758169476, 2021795822925709, 38859425881564841, 178876797943807, 45929433655728680, 65003333965092706,
  2759578111411002])) (.w [2741085025509754, 65741726228282253, 9018403344141727, 153588030504959, 2455216767657601,
  46169254075450895, 45807083332201737])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.s 3 (.w [66773135184992253, 54953612652595441,
  30391945535065971, 1118340764401663, 45506921674534639, 66279592857806038, 29963355896420294]) (.s 0 (.w
  [54827422196957183, 66754856886990820, 29805993940829482]) (.w [1210090974435816, 66697887741443460,
  38212029065831427, 30272442097202053, 66210876944349531, 45433263568715775, 54929895172934572, 29857599823852824])))
  (.w [29590064581415099, 46056755381141503, 30187795237569607])) (.s 5 (.w [38323824619083839, 45409305947724474,
  30705444140999956, 30112053203075179, 30367550571062529, 54995510037053439, 38536117923009824]) (.w
  [2250569340677592, 38740831545823542, 54663738824127664, 45966183110803455, 39296271241883052, 55042399908630050,
  30478055668056895]))) (.s 4 (.s 5 (.s 5 (.s 3 (.w [66489668345435472, 54761588938244095, 38134796511895130,
  66319384980993274, 3350557918363517, 29519896032360095, 29605123538334838]) (.s 2 (.w [66787635436110107,
  38004724211893751, 3280394852177500, 46514633254633471]) (.w [54686134952787967, 785996321659918, 38109213538286926,
  29395031808359240, 38268301768583224, 46566745108683244, 66373741138952378]))) (.s 3 (.s 0 (.w [54847297112186305,
  29618235082058971, 46173647211069439, 669714782298460, 38303427533961321, 3189002011616186, 66178577429943526,
  29691299140476184]) (.w [46319482280689660, 66405841943700647, 38162129763109050, 54903712075990512,
  460626652561407, 29821197006680205])) (.s 0 (.w [29780416339236048, 3332757968837607, 612427976671231,
  3218962122058873, 29559620728301629, 38292011955875058, 66377450263298598, 46418745105923040]) (.w
  [66357727513029710, 66609514107520168, 38082848273863807, 512134529253208, 3230778839827651, 29641734277560276,
  46380905152905215])))) (.w [30859993008688990, 30087591218524631, 434008992140821, 46204433536647167])) (.s 5 (.s 5
  (.s 0 (.w [3118699246485230, 54908373740552191, 657631951624584, 66673975373702012, 3254697741832683,
  66542032066844008, 38303806659273719]) (.w [66404396631219132, 3044342619545680, 38273587446022143])) (.s 3 (.s 1
  (.w [55009822025908099, 2902919037761849, 66309420697793653, 29782477600296737, 46255904424722431,
  46158606850571585, 2992120571564901, 38456622845570326]) (.w [30208605545301775, 460283055177727,
  38420708083787272])) (.w [2913436960921800, 30337106775636060, 38213600088234312, 66154178898596171,
  483922555174911, 66313884885405710, 3031149886731813, 38391313100285821]))) (.s 4 (.s 5 (.s 0 (.w [2614984904447627,
  386134739779583, 38664882179178522, 30201182003179755, 2744593147885276, 46229976031757165]) (.w [317415263043583,
  66061204922112489, 38685977837208500, 2841966871970760, 29735536414393435, 46010450241031343, 30442044839201156]))
  (.w [30275536080986117, 30695687422853236, 2508471698094927, 198255690383359, 38840114596923970, 28036756428654503,
  46072074571133074])) (.s 5 (.s 0 (.w [30574738314804230, 381255656931327, 133486094213563, 46341398425622218,
  45855288045241759, 38716766671920764, 2621186223168288]) (.w [2684191511664394, 45998700582079730,
  31011932540051612, 38778061907949675, 66200428294208301, 265738216538111, 38607362888521318])) (.w
  [2673327406822181, 28213204772649919, 188772402593791, 2433913931136003, 38961954759270010, 45921951660916723,
  30924521906034087])))))) (.s 3 (.s 4 (.s 5 (.s 0 (.w [55041071050129407, 30310650563089973, 45324336188543922,
  29690283696743199]) (.w [66058593009878264, 45506999567253503, 38419755049402733, 29869676599414284,
  882265467734352, 29834776196057832])) (.w [45841800857911295, 30014519260428700])) (.s 5 (.s 0 (.w
  [29782547666197308, 38495073809904807, 55170538544300031]) (.w [55250261573813527, 38719308439847882,
  65914897770910596, 45358565497503743, 29827557786024680, 38640345088429486])) (.s 5 (.s 0 (.w [38625639468224076,
  30718706096890805, 38875381651116961, 72360595313048, 2737176439375755, 45888530102091775, 55323629335359100,
  30146151672422196]) (.w [38884732004960600, 45706799132237390, 65714309468279246, 2691406157012395, 99849399697407,
  30106429571082430, 30158987748154230])) (.s 1 (.w [55442611339007962, 38970132580211659, 19845507916590,
  2456592928359868, 39416117770810886, 45743600725655551, 30441427797564857]) (.w [28427529538764799,
  38873659341941279, 45867189426866129, 31161740261665727, 9038381136053459, 30344749129326098]))))) (.s 4 (.s 5 (.s 0
  (.s 5 (.s 1 (.w [54858269847513781, 45576848781241229, 675718614745087, 29588067796914632, 66338351480350263,
  3565993346224290, 29398207856235638]) (.w [657370514456575, 54736257940936983, 29354157212998619])) (.w
  [3326849754163386, 66116797355462933, 46164754988541382, 655927405445119, 54941660685906799, 29690807764479311,
  29569650880757177])) (.s 2 (.w [670358495559679, 569967804554745, 38270771491085267, 45521662532815633,
  29520863587451167, 45639317529558724, 66208606737784637, 66092264857630877]) (.s 3 (.w [3481329307489104,
  66200911133650599, 476145822401567, 45499921461149695, 29570830607776446]) (.w [45505585336930248,
  29229292807442678, 66022722805243067, 324355930193919, 3648799305569290, 29533432552749448])))) (.w
  [29801512534236027, 351073109632917, 3401820421441733, 46097162433462271])) (.s 5 (.s 5 (.s 3 (.s 4 (.s 2 (.w
  [38375168591377602, 487719727561202, 45475526046908415, 3362928056861737, 38240672247967747, 561696547564867,
  54952438201830537]) (.w [45377251910664080, 54912372501950141, 360571094433791, 55052067948640976,
  29096857950728107, 3386222214603981, 29390982506866535])) (.s 1 (.w [38475219082894006, 29275349144583070,
  9078325255672082, 45275140052746239, 66591925154312844, 38370917497667514, 3190653623326362]) (.w
  [38388459786108910, 29083525663686655]))) (.s 1 (.w [38255621409404963, 29185735654871706, 29335110347696596,
  331983792111615, 66569868565525628, 3553621650571297, 3367401579448400]) (.w [29067458174457466, 54962471622397784,
  38188930754429247, 66766675575235619, 418020576985087]))) (.s 3 (.s 5 (.s 3 (.w [29387884226150399,
  38493557251579788, 45234025511034841, 38589059052243855, 66128864723306328, 29649558910109498, 3123404533370555,
  55163245101848093]) (.w [29339514451697578, 66154809416429453, 3122009160868047, 29450440942925304,
  3209818501660779, 38451815697259514, 361052130770943])) (.s 3 (.w [65914086044364985, 29740508269734061,
  2993435940119485, 2843891183966332, 38673429169850506, 38555478088025259, 66062304102349593, 327791904030719]) (.w
  [65824810805268719, 29779247627366286, 66040244618496994, 434593231419940, 38568068256230239, 3009511961337306,
  38433360886582737, 313773130776575]))) (.w [38454672326837002, 3269401058001842, 66258084350650680,
  2897008975597436, 29067170670871813, 351981159841791]))) (.s 4 (.s 2 (.s 0 (.w [45982131971448749,
  54861579931928656, 30046285566700479, 318858372055039, 55017259899990429, 45889246731432876]) (.w
  [45942037627758885, 38702193763239301, 65687711177200926, 223269579915263])) (.w [3019122703925496,
  55253011400523024, 29841229493154106, 2866427454080354, 45823556381142117, 55013379337920194, 181556857536511])) (.s
  5 (.w [38928488290304343, 2852688932395466, 38674360901479377, 66052818036480397, 65633904255444021,
  45772414253815500, 169187351724031]) (.w [39092175799545099, 45925398996862447, 2644122611154026,
  69406671503359]))))))))
theorem root5 : check ⟨true, false, true, false, false⟩ start tree5 = true := by decide +kernel

def tree6 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 4 (.s 2 (.w [10264150212729663, 57632689394702629,
  65992763231613088, 1277526688415036, 27065509509857279, 29748195762209828]) (.w [57590223367452326,
  1242783786117550, 10308952302551039, 29718836621190640])) (.s 5 (.s 2 (.w [57854653995714300, 57615510690057759,
  10290547955187421, 29984369928023811, 30363975974857601, 27223014550536191, 1228656678286064]) (.w
  [30220562099760609, 57545076702381834, 45131599871383899, 27072381457530879, 3182949041510602, 29982178163094623]))
  (.w [57875064338049171, 65979357508702216, 30115488694462071, 2937689840424939, 10481168533020893,
  27186661947342847, 30018459814911467]))) (.w [1962765694533631, 29427673740276203, 65532901561527434,
  58117780977218129, 30112843677379691])) (.s 5 (.s 0 (.s 3 (.s 2 (.s 1 (.w [1176185971427999, 27271590207637117,
  30317109316700803, 45360354644425421, 45060460407422975, 2667432065669772]) (.w [1179901550628046, 2440458336140658,
  36060510516371878, 30298422879239032, 1438161209131007, 64167175835184982, 58170488051080168])) (.s 0 (.s 0 (.w
  [64183336252512405, 1305601338507263, 29993239143849470, 45037735797875048, 2758965960379599]) (.w
  [2664185512644988, 36099293675040082, 1362363626291199, 30045052116763019, 64247092549967897, 30031994780860248,
  2672582646262889])) (.s 0 (.w [36072965943247465, 29942112833944770, 58016349603234167, 30198914715121688,
  64251274635559920, 1422149571051519, 36029050039152755, 2491575559472046]) (.w [2432679490969310, 29929947653214732,
  1419183043886475, 30252173295645462, 36128508979707903, 45043877628846196, 57996696580590624])))) (.s 1 (.w
  [30019418048763736, 1243750609330815, 27203256830527440, 57808954819466616, 45135433356541951, 2730659265006447])
  (.w [57970309653430152, 2457079168762603, 45056230728714648, 1452179982385151, 29665732772193280, 64331465028851380,
  2675185470602625]))) (.s 5 (.s 1 (.w [2684733191576528, 30071986973062913, 27262650286872355, 36098741842763012,
  45255898599260159, 57960963871992598]) (.w [1135411434988981, 45046716512075775, 29810373887431994,
  37951707525717157, 64100708703034495, 58034286951780283])) (.s 3 (.w [2375632907328420, 1100130549816664,
  30450907000442651, 36162044084355071, 27318163884691844, 30194927609911004, 58204161092396136]) (.w
  [2404015375616579, 45130966590554111, 30096116174373385, 58163963760666772])))) (.w [22451616773060823,
  30105273861046352, 30919576451161727, 27477341474686594, 2401402114539519]))) (.s 4 (.s 5 (.s 5 (.s 0 (.w
  [1222931807993855, 27070753471850765, 57937460592306121, 29394358468756734, 66255130431993958, 3056581523209214,
  57554626008660517]) (.w [66036090547923731, 29494193256660991, 57601130227016408])) (.s 0 (.s 0 (.s 0 (.w
  [66072747292167491, 46504000739106793, 1088943933927621, 29481491379528757, 2679453858623300, 932935616167935,
  2928278533664796]) (.w [29575908240721164, 46519032465461697, 2731402584866362, 1036497476496918, 65994134840949886,
  894383989719039, 2918036501804629])) (.s 1 (.w [66420606145975206, 65715694776560157, 29450767557327184,
  1379887092858879, 2943622399576262]) (.w [37239360720081313, 2769331014770120, 29696511235107221, 65998532133871212,
  2760807845477341, 66010419083685033, 843050540597247, 57812390612342018]))) (.w [65989266970203631,
  2887802872535277, 37075396901701999, 29811211578294036, 748148943224831, 57751852950755774]))) (.s 3 (.w
  [65688619918936698, 29779599898641948, 37621439611797503, 2179511146111341, 37447119588115900, 2495588755852315])
  (.s 4 (.s 3 (.w [63198380799171773, 2662968444764644, 65891606974143797, 37504007756028002, 813987821529000,
  29700768657910926, 37322097571135487]) (.s 1 (.w [45899402104805029, 57649250681204133, 66085600554130056,
  37218949636554751, 2633352412171707]) (.w [63194774403809279, 46471073943947467, 2700009005527688,
  37373827723141478, 29639193953248865, 761933019200093, 65913459407655468, 37260506328513892]))) (.w
  [66011450217635990, 29771134319796085, 734288212793037, 37347661216481279, 2691827371404618])))) (.s 5 (.w
  [66876832836662520, 38009910813786111, 2833958718588350]) (.w [58041639316950573, 37449503481004031,
  2578740816341690])))) (.s 3 (.s 4 (.s 5 (.w [65508972043525586, 3159722478683594, 45079152105095167,
  29664842503946919]) (.w [65152042540204031, 27754653528733157, 1748663306756784, 2565245432067601,
  29948902201455277])) (.s 5 (.w [2786302633857017, 57722505033163252, 29162760692571075, 29975299983020173,
  9572898074432415, 29555845044960303, 65296834802771600, 36067829681750015]) (.s 4 (.s 1 (.w [36246294162833407,
  27591779560640531, 30169775111033426, 65019931386676812, 2607579069155785]) (.w [64765273775089874,
  36217373747787566, 29981831612213070, 2617951454284739, 511204187439103, 27912142089050963, 30104217270680332])) (.s
  5 (.w [64835800237177105, 2417899266331502, 28076105388936313, 30236640230683644, 361533167108095,
  36232881230590940, 2535482471654049]) (.w [36389093235490815, 364990287737164, 27882267664959176, 64840168900651554,
  2376824196270525]))))) (.s 4 (.s 5 (.s 2 (.w [65539349252198537, 30094254406516748, 37015307995932523,
  29341154981969919, 3157961049077220]) (.w [3452335592409407, 699701712125951, 497397470856606, 65255004272741865,
  65674588914235097, 29421996396851075])) (.s 5 (.s 2 (.w [65386257879976859, 29455652653218043, 37063300021747711,
  2847340409039791]) (.w [28208176969023487, 29774580970321362, 390780453112370, 37068573286075489, 3099671073552798,
  29584363965884414, 65486606666609380])) (.s 3 (.w [28449152664826678, 2374895678827705, 37325189947588607,
  2728316516706306, 29445075998447706, 65306512675182026]) (.s 2 (.w [65163800606380006, 56580525759470613,
  29218084914379121, 65350444690619788, 28363576995856380, 2905674960488600, 37134974435983359]) (.w
  [29460454931030922, 28466520830922963, 37071477639479295, 2966970895660682, 28191988023315731,
  65387293172298359]))))) (.s 5 (.s 5 (.w [57754256821110834, 536745847078634, 3229820745077963, 29266942619130895,
  45057436750446591, 29127184158047426, 36113860048218595]) (.s 2 (.w [29565555430600543, 523870161548899,
  2906765146456063]) (.w [65367686795841643, 22005075963466780, 36196060225339391, 29489185246561288, 497452025030070,
  2953637677514499]))) (.w [65060659358324536, 224369091543039, 29978185956340988, 37314128996375471,
  2710650956569251]))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [1086523646672895, 38009874967897392, 29795431047820608]) (.w
  [30062503329267711])) (.s 5 (.s 5 (.s 3 (.s 2 (.w [29678984502072306, 1976099656002792, 2498848442115419,
  64093968756899839, 38419154636480088, 1302843282114716, 30039075001491870, 38294962015360290]) (.w
  [64205706626072575, 47562674789575195, 1328444763386920, 2360863050885339, 38344314254766286, 29943834213503479]))
  (.w [1938548515880414, 64394129985525898, 2805408730694727, 58299955150519850, 29590298848720016,
  38218611864633343])) (.s 2 (.s 0 (.w [2496457734197230, 1203965232414719, 38538298528025662, 58371148626376400,
  64059301260380732, 38455233932429628, 30010494249449900]) (.w [36268009517481983, 58346755023703019,
  30083961022658126])) (.w [58262229017117824, 64079743825215487, 2627085201000976, 29956760912003632]))) (.w
  [2439678863081471, 22434850313611703, 30279164560888455]))) (.s 4 (.s 5 (.s 4 (.w [63272462341676622,
  756289411925609, 37360245357293847, 867926991175679, 37530891283326665, 29564721446046438]) (.w [37846513152391585,
  2646733558498595, 748286382178303, 423930476791248, 3189202800849382, 29674314689394919])) (.s 4 (.s 3 (.w
  [37319486231019519, 2055208409252094, 2573001113742304, 29878288994128542]) (.w [29708326733214325,
  37550411192963370, 789462345283249, 63184054165438463, 29913661257286986])) (.s 3 (.w [2361959800449418,
  2695878452823520, 37516230092914687, 30031731480431118]) (.s 0 (.w [63072586858573789, 37580139206279167,
  29994475510900131, 649450695984374, 2768032152035199, 30075630762051166]) (.w [58043288561817863, 747985040632682,
  27963291315666515, 37449503481004031, 30137215400365344]))))) (.s 5 (.s 5 (.w [9073912060424573, 2920730096439523,
  29571920728798394, 28981225071852532, 38107561190227967, 57921449614263005]) (.w [29578170497744475,
  38349127701415657, 3121173680680408, 2855092191926272, 30022097375855530, 318102457810943, 58087956147582788])) (.s
  4 (.w [37478728953491335, 37869448203337727, 406297114100079, 242041698052712, 30800826039860692, 2733414053110815,
  30501832195830715]) (.w [38376604802985428, 224643969449983, 19670264397817618, 30992278566435201,
  2518106168174972]))))) (.s 3 (.s 4 (.s 5 (.w [29660425670885375]) (.w [29914275417948159])) (.s 5 (.w
  [38058977350773124, 333153332672504, 36098341129420799, 28950901754430264, 2864298665688686, 29687375378384085]) (.s
  5 (.s 0 (.w [28127139134515529, 36256990221732814, 29802547451572550, 2446425776593302, 55551453852288844,
  337343911297023, 29985405226427776]) (.w [36205784628260080, 29653900212506092, 2525374394650678, 74835510165503,
  30040105808117470])) (.w [28216015141158927, 28129574624170568, 234539574099967, 2291185891459053,
  30343292823826959, 64762760003340342, 30197264057089300])))) (.s 4 (.s 5 (.w [57386194860784539, 2559388611052240,
  431558313902079, 29495518701212175]) (.s 2 (.s 0 (.w [28192027891990527, 258135128405351, 37201607268255455,
  2743696669022263, 29986294866758163, 29798845742845325]) (.w [179495273234431, 37338749472346703,
  29851342159730057])) (.s 0 (.w [28182407165247487, 65316080029886226, 37083180187408554, 184759904054449,
  29697210102174550]) (.w [65240968742055044, 37070261158712828, 224369091543039, 29756367484506796])))) (.s 5 (.s 3
  (.w [36630785835068264, 36313307425568871, 308481731067903, 2621580360048586, 28862471391507285, 58008036244323073,
  29440412965822960]) (.w [176540335734783, 9837566577257, 37998373071921260, 29004846838487468, 57726904228794910,
  3136222965365597, 29154037694582872])) (.w [30298829909409055, 65068006378755611, 58148290928838814,
  2480638012958997, 29976949889980786, 2786305147168676, 157367601725439]))))))
theorem root6 : check ⟨false, true, true, false, false⟩ start tree6 = true := by decide +kernel

end Cover

namespace Cover

def tree7 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 4 (.w [65930844244441596, 29717745963054360, 18037282095235071,
  10125892029390365, 10246215379841169]) (.s 0 (.s 1 (.s 5 (.s 4 (.w [3298674939098639, 27038365316546559,
  3093476576279578, 45545624631815974, 66295122680933513, 29858269230504880]) (.w [30314497937671544,
  45451143540953348, 27106741195898879, 3276752470118271, 45547149888455386, 3071694219803415])) (.w
  [2897719541646051, 30006015919390719])) (.s 4 (.s 3 (.w [27146529772929023, 30028045417799504]) (.s 3 (.w
  [27067914691543039, 29940134474954642]) (.w [3192298506864938, 27023492719171124, 66302614505625836,
  45590160804844885, 29794303716049713, 45652547418980351]))) (.s 3 (.w [27122203078164479, 30126286388357043]) (.w
  [3094166691242979, 66010417689851550, 45602313481486335, 27072950176969428, 29989529461137580])))) (.s 3 (.w
  [27161373179903999, 45273691239288246, 1296051695030967, 30131228917555189]) (.s 4 (.s 3 (.w [10366753471770023,
  57806206505386496, 27064341278752767, 10309664296353306, 29981419841230673]) (.s 0 (.s 3 (.s 5 (.s 1 (.w
  [10261624664816949, 57703884768748643, 66203796058416874, 45581216602128383, 27028395576392491, 29829553025086645])
  (.w [10247814615524381, 45554209847771135, 29883978971118223])) (.w [29971656181022719])) (.s 0 (.s 4 (.w
  [57642176892896954, 66163799705222767, 66391471600316656, 27034242147942399, 29863790792895211]) (.s 5 (.s 1 (.w
  [57684917975304695, 27036276083010330, 45608360795439103, 66326804109115726, 29896140474453782, 10218450059589847,
  29579820048197448]) (.w [45543558328877055, 3200954931176878, 66262071092657283, 57651998864908403,
  29862193737885705])) (.w [57835761265425234, 29959492833640447]))) (.s 5 (.s 1 (.w [10230307259426922,
  57686020085957729, 27025305628564858, 66549936568970637, 45586989038174207, 29794855108880844]) (.w
  [66380405857275454, 45557714541084671, 3159448492232534, 10225745692869591, 29852296950844696])) (.w
  [57848609646989977, 29950628021141503])))) (.s 5 (.w [57686017346882210, 10213844546748415]) (.w [65933233248191268,
  29975367032766463])))) (.s 3 (.s 5 (.s 0 (.w [38051979596358342, 57800778109593565, 10228213411455842,
  27070366875940879, 45433469727145983, 1198748444221875, 29826108461154953, 30055158667942862]) (.w
  [45378494145757183, 57800778511021699, 30220284845358626, 38134568102608136, 10287991271995717])) (.w
  [57987014786085946, 30113768058912767])) (.s 0 (.s 5 (.s 1 (.w [27115543294109360, 45553316494573567,
  30024988279785381, 10259287354846660, 57647673351978472, 29902526266903524]) (.w [10236664689114540,
  45613239878287359, 57751368551720669, 38088733639517036, 66285227316950783, 29972623865480205])) (.w
  [57916439850404849, 30045254740606975])) (.s 5 (.w [57767381583485257, 45288844932670936, 38119464710584889,
  27263287745584565, 29869198374391373, 10245249347616767]) (.w [57935547895229072, 66294313433466166,
  30066351619964927])))))))) (.w [2413702900875263, 37298082224200094, 65845443705591526, 30218823980426776])) (.s 5
  (.s 0 (.s 1 (.s 3 (.w [31031861236889032, 2101786584946216, 45090157337090425, 27205559803445247, 45257193866856410,
  2810911988594541]) (.w [30363563536955707, 45364063055642623, 2792218600230896])) (.w [38159514385343992,
  30780217612633613, 67239328506530021, 45440891430633471, 3266925540379255, 2857316338608561])) (.s 4 (.s 3 (.w
  [45164089378340863, 30379166363952950]) (.s 3 (.w [45400209500405759, 57985634135646246, 10450104276114067,
  30656723208965158, 38174565929772273, 45207460256533645, 30242001180362348]) (.w [45381311644303359,
  29983820686381858, 38176227589054165, 30372776069012765, 10495940120961631, 57984465381407905, 2898522769706931])))
  (.w [31401366086168024, 36117307704999935, 38357775597201329, 2730996199554088]))) (.w [2526815159582719,
  22500683304459824, 30484061742295147]))) (.s 4 (.s 5 (.s 1 (.w [29524568262914715, 66079362571228930,
  57570157798867447, 66170060169249357, 18093632066158591, 3147168392035636]) (.s 0 (.s 0 (.w [29560919868571647,
  18082538517108137, 66457237330660033, 3169172607097023]) (.w [29845487221735423, 66603905645196722,
  29591366618977426, 66389204959505173, 3162453373515623])) (.s 1 (.w [37958250167625568, 29968304753231024,
  10016652965925352, 66322945099390569, 3149825935671295]) (.w [10215125066281295, 30118425927255718,
  66285851818131770, 3202760741937400, 38166279376741271, 66889160103346448, 29850366304583679])))) (.s 0 (.w
  [37103189876518065, 29881292591049760, 46259134240129023, 2148590215225509, 30334428287865944, 2753741187079216])
  (.w [37271450099309113, 65658113016340198, 30488708320821478, 2790786969062575, 46258928081698815,
  66048630504906910, 30224410035799734]))) (.s 5 (.w [38124809778888703, 67015302709264868, 2943294040447319]) (.w
  [30933046735665895, 2684457639215103])))) (.s 3 (.s 4 (.s 5 (.w [65703655361757814, 45141549389971455,
  3179377049310992, 29781046914643854]) (.w [2951573285042810, 65372494621573119, 30061248687008995])) (.s 5 (.w
  [30349132727333401, 65770999485370003, 2968135292794380, 29761791183405834, 55354982260260376, 45094545267884031])
  (.s 0 (.w [45364918810478604, 30451397989143186, 36100540152676351, 65041273549687423, 2679131886034541]) (.w
  [2637802333542407, 30214580843821932, 45191371010605055, 65403902567589199, 9044539649072056, 30331748167590780]))))
  (.s 4 (.s 5 (.w [9846745102024703, 45353831043300593, 29461970703348116, 65725529723229537, 3315455160777809]) (.s 1
  (.w [2238556678436765, 56522755151129025, 30904936247304475, 3094594527741500, 65503954980569087]) (.s 0 (.w
  [56347435900095899, 30627240713222626, 65511791486182326, 65984718268680458, 3298538972841899, 46000474129694719,
  29955374631101263]) (.w [65674535318317058, 37136977679810133, 45992227792486399, 3140484434155356,
  30647377208365383, 30012138933604516])))) (.s 5 (.w [29916270220438984, 58641637881429, 45183330831826943,
  3090598497420102]) (.w [29998872931804911, 45661280673875214, 9075231536709631, 65241598252402444, 169587439317192,
  30269486767755869, 2826995688417822]))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [38124766305026210, 29910427127250943]) (.w
  [30160497303093247])) (.s 5 (.s 0 (.w [55062486443859899, 31308251935065319, 38493921763033663, 2809467273093330,
  55095084558843903, 29710969948279744, 31153906704646248]) (.w [9691569723011467, 67041291299886280,
  38259087636430847, 2799096902302811, 29678562447260946, 30180743092115676])) (.w [30387409015275519]))) (.s 4 (.s 5
  (.s 5 (.s 0 (.w [3380463787600925, 66736719913211505, 46758739560176554, 37967029860302847, 29662965092526705]) (.w
  [66986449562722569, 37943830650325866, 3456108806755031, 29718699787157503])) (.w [66482044466083099,
  3237038805036775, 46543289276432383, 30106358133155057, 38038133205054410, 29835885960006598])) (.w
  [46295555562799103, 30112921692061634])) (.s 5 (.s 5 (.w [66995375918074494, 9546450164978676, 38066601791326226,
  38291660668403711, 29228561471919442, 3064176614258456]) (.w [233646220902399, 38336606993561151, 67203937669553636,
  30437233676041664, 38193095532642610, 2923900808031272])) (.w [2704258797754164, 38335644371435112, 200729591545855,
  67068216663121553, 30431325276276969])))) (.s 3 (.s 4 (.s 5 (.w [29764535678140415]) (.w [30017423352528895])) (.s 5
  (.w [45183330831826943, 2984282097044471, 55145319802397182, 29210455718660019, 29863364090313529]) (.w
  [45535450331269285, 36094838913727278, 2860932534222241, 55427157280919148, 9151647594840063, 30214861171033151])))
  (.s 4 (.s 5 (.w [297349175836671, 3617398603194565, 29613454774990971]) (.w [92965437313925, 46086442195091455,
  3467379286264042, 30228392876782671, 29922052489555313])) (.s 5 (.s 5 (.s 1 (.w [3360247156786784, 9161474480013311,
  29348697760815640, 66883499857947075, 45132878947706689, 9258788138388858, 3240476575522719]) (.w [9115707308507135,
  3301496429960968, 66987334051768442, 320036942705090, 29383113152392962])) (.w [29502660530176024,
  36042925036687776, 29674102172047775, 9078403341324834, 97719095918591, 3081252149655185])) (.w [2656561346933864,
  29911462058090028, 45805666564244908, 2968132735864220, 69269232549887]))))))
theorem root7 : check ⟨true, true, true, false, false⟩ start tree7 = true := by decide +kernel

def tree8 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [66340753994688198, 66156997082785515, 36571680885178367,
  27448052962663289, 1815452520208906, 27739725667422776, 1198453767422844]) (.s 0 (.w [36746782239932232,
  27625446493516909, 27680961143504895, 36787427471168847, 1469932722552537, 66140367004497245, 66271898996958900,
  1577239491387321]) (.w [27930492211345600, 36876569124564178, 66076601021736609, 2305882491828263,
  27482158471387622, 1498222031798271]))) (.s 5 (.s 3 (.s 0 (.s 0 (.w [27708366747759886, 2440299155956236,
  36193105287839743, 31101748058432877, 943047277014330, 2204667833858697, 1442397702743112]) (.w [36289175116316671,
  36139331163417458, 31412909890911400, 968186882103396, 2095145740622305, 27662286699886885, 1360235615315617])) (.w
  [732899600427804, 27615407990030471, 22367296488975218, 1502014335604228, 36269452626493439])) (.s 5 (.w
  [1170519743543301, 36218336584012155, 897636025436160, 27463051682775039, 63996624287961866, 66861990911894302]) (.s
  1 (.w [1540832430729428, 36107690783449597, 2426555227509171, 55607045964172480, 27485729110097919,
  36422749343898315, 66727987298615156]) (.w [36448673021820927, 27466158553790854, 63774997857585921,
  2039044679686142, 36347605881258052, 27678676561384060, 990916421822186])))) (.s 3 (.s 5 (.s 0 (.w
  [27883157887446919, 655589461581372, 38947863673005838, 27673887644714149, 36333430459334655, 1074100556980395,
  2030680104891461]) (.w [21983361033855986, 36380778178805759, 27955569349037941, 27826866911286827,
  36134352184592316, 31133840000820177, 1991638130002927])) (.s 1 (.w [31266537642329815, 36393903598862335,
  27848453896748576, 36262053378880267, 1982447131413231]) (.w [22049400906210200, 39188106991485735,
  21585613117434278, 28009005199713236, 36299345598873599, 1914002913444076]))) (.s 4 (.w [1765763104026264,
  27965630673596256, 55910991769818612, 36598514796371898, 66506366516081556, 27831957688994413, 36491210377920511,
  1937621402671521]) (.w [21829703908815601, 31166756921715842, 22023630407936293, 2025309264983151,
  36578630887468435, 36428881812520959, 27866631952047292]))))) (.s 4 (.s 5 (.s 4 (.w [63234989543531867,
  46549229040886775, 1000693020229631, 27448211529666822, 66281863330951927]) (.s 2 (.w [1244115219708090,
  27411383264892532, 63491779982262271, 66447545952177435]) (.w [63678140137132492, 28216847914461927,
  1052232627781631, 66364470088483668]))) (.s 3 (.s 5 (.w [63411397623867999, 2244585114073054, 46634765529532934,
  36871111958364257, 36832597935992956, 27704575474805565, 27767616403668991, 66302478557581896]) (.s 0 (.w
  [36910471499542159, 56334582721269062, 27854065505402879, 1971294136278384, 66015368771667223, 36986178772240343,
  1717790549400369]) (.w [56341869251875174, 1168035314764340, 27957254250969749, 1758809633026815, 66276226897190051,
  36960426965073919]))) (.s 5 (.w [28071980266221329, 63345544935768063, 46558619556000968, 27993188192525389,
  46519264120459243, 37028137993910694, 66073233861334402]) (.w [27728613705619972, 37040072838610943,
  63125780967416785, 46294623396700077, 2010403545817267, 28140529825474119, 66000251880107346])))) (.s 5 (.s 3 (.s 4
  (.w [27917713372083844, 1187347980776573, 993967924492152, 46967633888658603, 66786330463268288, 27807192998832614,
  63668389037473791, 66611303330820021]) (.w [47350674433040060, 27901550663827455, 63760368249516054,
  67510220388867065, 2481735587496980, 66758637315526323])) (.s 2 (.w [66716996851372470, 63665708977881087,
  2625240046906536, 28066760043644786, 28220182604588262, 66604087219800185]) (.w [2568946667397259,
  28016174751023103, 31165107368803135, 66505894299450576]))) (.s 3 (.s 0 (.w [36736745068298239, 66583814345305509,
  2431089908569080, 27873831292647829, 2268504605377595, 63622560401562528, 27981985180515608]) (.w
  [36802491329396862, 66539009081632412, 523663474492354, 67081960761638420, 2318054153751884, 36642579455318695,
  27981333976317951])) (.s 4 (.w [36803297123040630, 28287204367269887, 63525359364872756, 66220013461676467,
  66612198822890134, 2247007130959879]) (.w [67353402412527018, 66476132207013848, 2202739137661494,
  36922017110006035, 22474086782662119, 28046136442879999])))))) (.s 3 (.s 4 (.s 5 (.w [36379867861385184,
  66101127368338341, 65724682850170876, 55688409926621594, 3970199089078795, 55856995911430255, 1057524027490303]) (.s
  4 (.s 0 (.w [36705757352799582, 65230660259895455, 1349474660498260, 29739799129677339, 65547111645493466,
  56137865695416293, 1046460191735807]) (.w [1566977516161964, 36883873467990015, 846051556961308, 65308940386685150,
  65622034278634280, 36682999720224198])) (.s 1 (.w [36769690257232407, 27785538567946173, 36566456746008345,
  1755493827507294, 65832936924874169, 55977992395948031]) (.w [1598155840849361, 28351189346418729,
  56019298023245582, 1267357715518008, 29162347049103267, 36617310617731071])))) (.s 5 (.s 1 (.w [27762144583226882,
  55680516140757561, 1216489593573123, 66603054952404716, 36232550267486207]) (.w [1705139488268685,
  55628983259505347, 862223274606591, 36481387425188965, 29461414168229386, 36270739179831008])) (.s 4 (.s 3 (.w
  [38851175609865603, 28077008695009307, 45063557883977253, 1757524208021548, 55566846189317284, 36424140168626175])
  (.w [66199396163303315, 1761017009218738, 28135617186793793, 27966718903531373, 55951401916834182,
  36511894940418047])) (.s 1 (.w [1995899606606979, 28007280159514665, 36177024930283519, 67394221838321901,
  36326641914122615]) (.w [21811906039552541, 36316319309627391, 28111531845988104, 1946411044531862,
  39003663837985318, 28010895356271532]))))) (.s 4 (.s 5 (.s 4 (.s 1 (.w [29204960598744503, 36585348603235465,
  911220261519359, 65939163128145705, 3962503520127425, 66127312722900395]) (.w [29193965845923756, 28963480283384202,
  36611708522035644, 65873740107589406, 856450838560767])) (.s 2 (.w [28355729261720843, 66066563104985107,
  28761934745302901, 824633720831999, 55851842000978971, 66265508076838844]) (.s 1 (.w [29043539752181484,
  3981950391152787, 65921221625250442, 1112927436294022, 36534709806694399, 66240906012530900]) (.w
  [65662217006941230, 1001685825001149, 36665001934585855, 28887075086141771, 66218572025235555])))) (.s 3 (.s 1 (.w
  [36461662332817169, 56150442093098545, 36745574008774063, 28000231832420351, 930898822339911, 65904601793543864])
  (.w [3535411252523157, 778338139208532, 29161867479264887, 65877033561800138, 27800489388724658, 65728120714955780,
  28069618803529080, 36784642543583231])) (.s 1 (.w [28366644082376703, 56555243852307172, 65879050225843777]) (.s 1
  (.w [660209763265397, 36776343695296860, 28390224746747041, 28067783078051839, 56363302558155103,
  65845020308261065]) (.w [56492153465957632, 678398674337791, 27950633316905614, 28427454042012614,
  36911238028037179, 65832582202826914]))))) (.s 5 (.s 1 (.w [28300313817223050, 3013282003540218, 36386825492758527,
  36269286382849223, 27937707099723393, 66466375736392435]) (.w [28785708316997511, 28396671616714294,
  36489080074141695, 744331238509441, 36316707095558118, 28022266037309952, 66457235387897953])) (.w
  [65956821017042171, 2860448437198953, 36511472687148368, 55835196372623553, 28170862293155839]))))) (.s 2 (.s 3 (.s
  4 (.s 5 (.s 3 (.w [66974689539065632, 30145863487212529, 1287065953332572, 38950687829481977, 63708894801817491,
  36620700570325668, 1216266018750463]) (.s 2 (.w [36659028552524484, 66789422242820885, 30123184573010870,
  1003035594443492, 63634991371780095, 38996243512147300, 1084860793970882]) (.w [66680089624746511,
  39068124088520116, 46837141158305242, 1020827826913279]))) (.s 1 (.s 2 (.s 4 (.w [36953379228500934,
  30086006837192033, 63323502565983959, 1237843934445567]) (.s 0 (.w [63574204259441304, 63442370678489087,
  770884001885795, 21588773918481720, 1601297402543207]) (.w [1100487076866966, 21546787676508468, 63501538147958783,
  21660516526623308, 36856944240745199, 1345490515100472]))) (.s 0 (.s 0 (.w [63387985511531737, 432229450047144,
  39391723854984415, 27932340595515082, 1684258181841324, 1282717752754175]) (.w [581572931616767, 21538814989862539,
  63420324939532638, 1538987568952941, 1548480402126175])) (.s 0 (.w [63449262858386033, 705886465032191,
  1398824842522049, 21514490886492451, 1152227957122834]) (.w [21123405536036880, 21742224282235376,
  36835539179279639, 333573035567382, 21424741620793300, 1112018572541951])))) (.s 5 (.s 2 (.s 3 (.w
  [21583759368710935, 38996578019148570, 1786824797629103, 30030205175201791]) (.s 1 (.w [710802250517213,
  39266792603880978, 63497414979354623, 30334220368446836, 63385661155525033, 21665465663760105, 30601265580259385,
  1038114052674163]) (.w [30817800363694250, 1646657713788772, 63548102476728571, 39218552994015569, 708841402531839,
  63421876038514949, 21501431341968033, 30153489487068503]))) (.s 3 (.w [39166258611262519, 1109063635042303]) (.w
  [635419574359398, 39334825623764687, 63435979767152639, 30744819850263480, 1850547481893671, 21601074880147472,
  886656572555153]))) (.s 2 (.s 3 (.w [1726370694561791, 21444257110433176, 30288484606197579]) (.w
  [30599340890105139, 21470302436968481, 63384440159600639, 63313815531574982, 30770039589525176, 39329393646216031,
  1350833327304155])) (.s 4 (.w [689719920828414, 30705582621527237, 63303083544750128, 30078377774093151,
  39647634872929500, 1152975380676607]) (.s 4 (.w [1608459316278254, 30919504687310807, 36809749159930663,
  63324637320130109, 21415189306178500, 950802680119295, 39509099346069497]) (.s 0 (.w [21469271013671307,
  684872591433882, 21553178267858564, 63419968129073151, 1523600436313160, 39449932056746315]) (.w [39319086417305874,
  39508341035220602, 734968066749557, 63426840076746751, 21399112064465497])))))))) (.s 5 (.s 3 (.s 1 (.s 0 (.s 1 (.w
  [875486133616639, 63898823337606550, 30770795317342851, 38776342160090518, 2112657615075744, 38663502870100905,
  22300363643203921, 1193541516975149]) (.w [843498474259439, 63869231013064427, 2115056195436008, 30400192666531061,
  38786861565683316, 38680476808153978, 22283321159141261, 1122051616145407])) (.w [38820389651631226,
  30752309965820939, 22044453393524684, 63745496870735124, 67409683674794351, 552029857636477, 1077933712080895])) (.w
  [1293094393741311, 30190598181410552, 31212249145146631, 38789344587260598])) (.s 1 (.s 1 (.s 0 (.w
  [63835645773628387, 27732801129350282, 22286345126920449, 772965550215247, 36530523990842252, 38930958429680935,
  1000074544939007]) (.w [30794709756973959, 21729923441825088, 36601676088943619, 67190880731414683,
  63806469095803873, 935546956283903])) (.w [22017101937147437, 396787470502461, 30440529542919663, 38641790618831447,
  63735243409711202, 38996928729733542, 915893185937407])) (.s 1 (.w [31398272831128218, 47054568983475759,
  67504928760668765, 38880453992511983, 38833860507900970, 933192394587239, 63722746143571967, 873874433066825]) (.w
  [38835438455549732, 47044335478393743, 63707542518706616, 38912137721355116, 914656235356159, 31502382597028223,
  67443700069698639, 847179331112396])))) (.s 2 (.s 4 (.s 1 (.s 5 (.s 5 (.s 1 (.s 0 (.w [2039958072588219,
  667200028866972, 22071390726485333, 717774934507519, 63627166088390650, 63653990999620151]) (.w [480704155529544,
  953505059835121, 21978688712373207, 36607758610464767])) (.s 3 (.w [2091506923527763, 30313125286340035,
  39127436193390262, 63604686082539519, 1387120906600535, 21934022933589155]) (.s 1 (.w [602437092910509,
  707905929364750, 27889255729006460, 1983325939957512, 21974840576060615, 38992808149614475, 63545206013376289,
  63636090883407871]) (.w [705766113044997, 1953019535700609, 603003686769179, 63588743163936767, 39017960401392681,
  30567660847538354, 21928523259711186, 63621481947305933])))) (.s 4 (.s 1 (.w [36729478342492913, 63548610989522943,
  27946724817270132, 21883237914140794, 1809467253340579]) (.s 2 (.w [36761907393224322, 21871761411511452,
  63531293681385471, 46857686599809301, 1821217358451364]) (.w [21828880483529882, 63496727784587263,
  1888767981374019, 502228589740336, 543586890362425, 28031090380350279, 39152647834982201, 39198002819641779]))) (.s
  3 (.w [30627241902726032, 38958322258897777, 1935552781746175]) (.s 1 (.w [21890247704227772, 27893626304649310,
  63643650025848831, 461464375583673, 36779359558197547, 1960917876989709]) (.s 1 (.w [2059731059742423,
  63579809631961087, 27982199601292751, 30952283258402567, 21894233565752173]) (.w [63580977863065599,
  39091490376583338, 63531617945981385, 21869219263178020, 27960058973103322, 527826826241960, 1896397018241563,
  30891673527471678])))))) (.s 4 (.w [63482227974995967, 28056671846775902, 21693916738712075, 1792492883348899]) (.w
  [28014579157060397, 21684708965561713, 31023752214848888, 63462986521509887, 31304401934343219, 1878327521059745])))
  (.s 5 (.s 3 (.w [30693006124990150, 36696495753656698, 988735831277567, 1769271584151399, 39046627273255083]) (.s 3
  (.w [30710393462301693, 997379391882965, 63628325582536703, 1739432653950516, 39095617409165944]) (.w
  [1710636904151432, 63494487641342009, 660943927246847, 21702641628364053, 30854702841340289, 63486067797204310,
  39216215724330371]))) (.s 4 (.w [63437079278780415, 1762267584552723, 28056313132502916, 39278270501082579,
  63399531472787747, 21663060941104959, 487812101934123, 31060929875436324]) (.w [2041178135847113, 28059261862936575,
  39131144937583785, 30890784325142943])))) (.s 1 (.s 5 (.s 3 (.w [2150343128322250, 38867203510232282,
  30486438218576888, 27682954008330239, 22079914740372341]) (.s 1 (.w [847388320764449, 63808738653413739,
  38765687871259241, 30628065053835413, 22113723201934501, 63664796584477353, 27859494344065023]) (.s 5 (.w
  [27839379665331532, 38847467561150512, 2107013914866194, 30630607976230228, 22103895153659147, 63672924522938367,
  22015383943353242, 587671875108931]) (.w [22020263720065261, 63643169649058181, 27946355762659327,
  30883703545351885])))) (.w [28014525483581439, 21898837082703041, 2013145913717907, 30908923626174251])) (.s 3 (.w
  [27818949852790783, 38887129716263383, 30660713246806155]) (.w [63655882092707839, 38949039024877722,
  447521406644307, 27902630701371422, 588880187015284, 30878824927572284])))) (.s 5 (.s 1 (.s 0 (.s 0 (.s 3 (.w
  [932798177214463, 27880857806239528, 1709081489791582, 39049303337882696]) (.w [39165500034012608, 1655407518094244,
  63519153109663167, 689806107475967, 27940824039704284])) (.s 3 (.w [911976175763455, 21906396490005232,
  1738138461301068, 27892584075332824, 39024703958928115]) (.s 0 (.w [21676734649474583, 63447463236257583,
  1786379119857787, 608304808067071, 63519550614154058, 39173401172423228, 27949248247591121]) (.w [1702814852034309,
  21720715349596716, 39297026997660064, 28056587511095518, 63504295585074760, 598752800800767])))) (.w
  [1072590012369388, 36787895233712674, 564942818246655, 63591082899888655, 21833966580992538])) (.s 3 (.w
  [39048811863080959]) (.w [1641643929413129, 21628768355652867, 28012741798820988, 63393944151271330,
  39276826538896886, 560407332782079, 39103650124105306]))) (.s 1 (.s 4 (.s 1 (.w [21796514258400475,
  36851211024961101, 27997139455967231, 39465116103706758, 1747071691094374]) (.w [39285964455235809,
  1740739270475742, 579179968171198, 63433154261701468, 28098638123106303, 21594413146368968])) (.w
  [21815412428554606, 28031018157998079])) (.s 4 (.s 5 (.s 4 (.s 0 (.w [21527407677480166, 414451608254985,
  21678315967882409, 31207232514084612, 63433780743897087, 28135701760043241, 39332902498682266]) (.w
  [21516963788128151, 422905505935414, 31208469447958084, 63431031964827647, 28099283952488747, 39287685631518084]))
  (.w [553054348771327, 21616331589729528, 28097909191257810, 31150470436759306, 1641180197116944,
  39232714365228889])) (.w [520737608855427, 36889171933917321, 21600939465927479, 63401207711924223,
  28122391389313090, 31199330749237507, 1533779035943883, 39340945837598114])) (.w [28100012512641023,
  39142141787364212, 30919302325450055]))))))) (.s 4 (.s 5 (.s 5 (.w [66602712270518149, 46927308877219010,
  1019522156855295]) (.s 1 (.w [866177504131094, 66254442232948367, 63482090536042495, 46697221578897220,
  28062835788206515, 66211905249878250]) (.w [66247983275086104, 36760476399443430, 323677628560695, 868748452992896,
  46714263334551551]))) (.s 1 (.s 3 (.s 5 (.w [63271535358421347, 28204834867260811, 36930847555410209,
  63508410095632383, 39595544080548673, 483342003112300, 824939155144041]) (.s 4 (.w [1587637733057908,
  63245547255676336, 28466100222443717, 39493015571342063, 774468502814719, 37095653395259496]) (.s 5 (.w
  [39388423689883069, 63366015357240232, 1494521342188449, 28126587143485611, 39559810578149937, 36900709739790335,
  498603397205285, 36969989900442175]) (.w [39543455331879472, 63293481395744575, 1081176085687826, 28190147722464400,
  36946476911296511, 1510320503286883, 21429619182588788])))) (.s 5 (.s 2 (.w [46522213411973308, 36943542008365165,
  2086599174004586, 66293475126159938, 46307315691423740, 63320737204666367]) (.w [28185122053184334,
  27928834123944904, 419135186380182, 46539807625462766, 63486986194639336, 63155947899453439, 36981047412915865,
  66066226506125496])) (.w [65907273580952797, 337716701606153, 63277443934322687, 46467986865798627,
  28400635376064156, 63170733768151851, 37122588214838855]))) (.s 5 (.w [399925031082307, 63404368807854079,
  39225695814248311, 265210608075531, 66901502979593809, 66165586132914806, 46652828279440303]) (.s 3 (.s 3 (.s 2 (.w
  [31174660431917044, 573358844082621, 1648729156441720, 63412752584015871, 37003672836442046, 63266241356430742]) (.s
  4 (.w [39736969856742181, 63141438214759450, 30718843333390072, 37132459060391724, 745743761539071]) (.s 2 (.s 4 (.w
  [46500627056665341, 482157676709960, 1411782494227766, 39570461835836359, 21249783180786897, 63250574618918911]) (.s
  5 (.s 0 (.w [21463636746456898, 369048814260462, 63365205237202516, 63310291844202495, 28141870987524976,
  39444087801187263, 31428921447251360]) (.w [326848346726860, 39449722755810578, 467642797489423, 21528988563109720,
  28184060868333846, 63342589998268415])) (.s 1 (.w [31179401004360179, 28218237683815027, 1566117545579198,
  46600758242304344, 21500607397003663, 39469307033506884, 21376640009078842, 63288026733740031]) (.w
  [21338361721504997, 63244870902349823, 39569639555277972, 31153219496367751, 114049211522566, 46591765431256693]))))
  (.s 1 (.w [28240773222943183, 21303934274178461, 39592659349993926, 37045296606382141, 63218551342759935,
  387110204283621, 506046328643478]) (.w [21226006850110771, 291851617697791, 28293121095696762, 63175993835021057,
  46490749678494796, 39591217838321081]))))) (.w [163611449263041, 221697838953891, 28242747247092689,
  67427138260495286, 37091549024833642, 63209136774447103])) (.w [37134025815572985, 63373532993267770,
  110432199114751, 652839941946805, 63119233493654216, 28337241287313163, 46443379500810442]))))) (.s 5 (.s 4 (.s 3
  (.s 0 (.w [66867281439669540, 66739944673229186, 28079500327122667, 862932433870578, 63622553146490879,
  722421282325744, 46964071056277853]) (.w [528927875453805, 63675467143577599, 66714316371707436])) (.s 0 (.w
  [63602589138531639, 28343829216100351, 28900732497953558, 310961039618768, 66491666026793873, 2490328786552683,
  58463026457352309, 46879505076749067]) (.w [63624946588759751, 22500887904951723, 398985281929215,
  66581421329592083]))) (.s 3 (.w [27993359884746751, 47001792602348659, 640268596349398, 63650444330845853,
  558455448994093, 66853399547621633, 67098661154523571]) (.s 0 (.s 0 (.w [38261639486155454, 321509030969436,
  28483287970240371, 28276827726282751, 66849692550559119, 2670320147736796, 46999758231622190, 478479928947996]) (.w
  [58380356720558116, 350125733969919, 2707421015157278, 28499794089854674, 58213162438944846, 47007372104154090,
  66828388868709651, 560992387664758])) (.w [63685578266123131, 58421176746834206, 384554191814655,
  66723936193934373])))) (.s 5 (.s 3 (.s 1 (.w [63470990221335840, 36837937183139006, 63597578018165353,
  609681594938295, 488183162732543, 30730868966893361, 28042252163886961]) (.w [39343206215974885, 47106514469076162,
  63391654275512811, 31316496393432055, 387440409837567])) (.s 4 (.s 2 (.s 0 (.w [66638585207039067,
  63430550928490495, 28186086600459426, 2243989558150325, 305513771496056, 67092611979072069, 46735534205393213]) (.w
  [46668154883921529, 28136646273909642, 63395916312215551, 66978469329776595, 226223171063118, 63475979344238359,
  2210240408189253, 66542309427178738])) (.w [28199374660831124, 160512783993692, 2300392813957903, 66617145195292952,
  46699302027484442, 63295310998274047, 66272929345072338, 330696840672493])) (.w [100539564993271, 63470019387045972,
  2514177442410658, 66656106274263120, 327035989786623]))) (.s 1 (.s 3 (.s 4 (.s 2 (.w [21522391677270255,
  36891057386757444, 31193969853734641, 28038326050678110, 63410416121806847, 388287011966123, 28154329010371976]) (.w
  [36868095331860785, 31297667237271340, 21543902295276627, 28044239785847057, 63421686115991551, 375374206886220,
  28179212531063977])) (.w [105987859079408, 31120852872996205, 28098706842583039])) (.s 0 (.w [63311322636353535,
  158692434206391, 2158279256005011, 28228910138098294]) (.w [46570238238945005, 2203358237576863, 153725469458431,
  37065052854082449, 66275194238542730, 28236297794311528]))) (.s 3 (.s 2 (.w [28065244293438371, 1678336319463970,
  405057454906708, 63313796537516031, 63426241524644476, 31258291739970256]) (.s 5 (.s 1 (.s 2 (.w [325686736094246,
  39319704506596447, 39373030665212522, 31292650976903888, 21534761021666625, 63361831451754495, 381345246128604,
  28103882728745055]) (.w [28137965294261408, 39542081047411036, 273228639502335])) (.w [21442057882289026,
  28216986115965601, 39505385301055504, 31037839414152184, 63400520517156863, 46648638698452204, 28119116651334596,
  250269376891960])) (.s 3 (.w [267907155684908, 63314277573853183, 39391036912768943, 31338349692304434,
  21496004189546089, 28193924024989926]) (.w [39464979054236117, 115498387733857, 63296204351471615,
  37095352496878884, 67373400456082762, 28241971838323062])))) (.w [2395355131093723, 63268225282024029,
  46226497586222592, 135995844460543]))))))) (.s 3 (.s 4 (.s 5 (.w [36527116345978751, 666290063168818,
  29307499164185534, 66612400260405665, 39340871960654090, 950940119072767]) (.s 3 (.s 4 (.w [65211486551678516,
  1398991107391487, 39692371902520306, 787063099714477, 36846669258463935, 29838627146766694]) (.w [56106842853196140,
  1472080558263546, 29608346932720974, 36570756261767925, 36768493466550271, 1088271672762422, 39430626901064833]))
  (.s 2 (.w [1748569883941424, 39629356127710986, 28242412838902003, 36689145569747317, 21403368800750699,
  761617960665087]) (.w [896337286044755, 39846716079468776, 29552468797871527, 36692489725280255, 56032914043795426,
  40009029197385106, 747778259169410])))) (.s 5 (.s 2 (.w [28933793450208705, 36072383912920995, 27847814619906396,
  39113273408234008, 790548860370943]) (.w [55394786617902857, 36127831570785105, 713990005623488, 570646534815743,
  29411880353755627, 39032457686073568, 28949539431161589, 36300780335085110])) (.s 4 (.s 3 (.w [361071858784538,
  36399813473861631, 1850697638973157, 39364304455883164, 28313736500764867, 294949594461357, 39319089421566113]) (.w
  [629058090041343, 28221340224482799, 36445826623073134, 39408079929971313, 1544749417912759, 36592335426948191,
  39556307961467302, 334462544267924])) (.s 5 (.w [28153594264813832, 36430805957869567, 39028478141511168,
  55585747439486422, 30089718252585283, 427407704143665]) (.w [135858405507071, 36343502902644803, 39244183508890931,
  39196836723896308, 28215383478238810, 21731366655649929, 64820133944114431]))))) (.s 4 (.s 5 (.w [29104019358705239,
  372964748600911, 66137549528420040, 768970944675839]) (.s 3 (.s 1 (.w [39926634753260524, 936450377902005,
  36927878473197210, 28560862280897093, 1424627599296396, 28110810391815217, 532438505750527]) (.w [28276076482419015,
  28932756734569886, 46383999007777849, 39808437725268706, 63288109896732663, 37089898183985045, 443103185993727]))
  (.s 0 (.w [823753793102821, 66067867529272128, 46488117973512095, 29278416414721020, 28867957753956049,
  28439385955098920, 373490356060159]) (.w [46396995685186705, 65854427260118718, 36924089300998065,
  28556661073592503, 321813309554687])))) (.s 5 (.w [1128246082873911, 28887068612163513, 66560310945261367,
  498834681626623]) (.w [39601179211097318, 36691391207546931, 28397034511932524, 28207918182242384, 539241733947391,
  249302082026273]))))))
theorem root8 : check ⟨false, false, false, true, false⟩ start tree8 = true := by decide +kernel

def tree9 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 2 (.s 4 (.w [30056528267490359, 66404939492179491,
  27101999552004095, 46693591309423543, 1176491160429581]) (.s 0 (.w [1633805559398399, 36584746054996548,
  2158963226321426, 66222417829021450, 39232499110851901, 30055840516303938, 46676320764378681, 66643050986476144])
  (.w [1681290717822975, 30057841196681033, 66615571763271252]))) (.s 4 (.w [29968155133565595, 27287169523566826,
  55644496832899033, 46665415065026659, 66335602158230741, 39407048522866187, 1102260406845439]) (.w
  [46583942194127912, 66181397639971360, 55657565173550304, 39434813457826139, 1701037829500028, 1348138694606847,
  66510080058948195]))) (.s 2 (.s 1 (.s 0 (.s 5 (.s 4 (.w [30500385956736958, 46478172633664286, 1889461025422787,
  36863409156887325, 66189710310374045, 27363752038891519]) (.w [30570135439884734, 66341514925726969,
  46726460685218437, 27236521437520818, 1877828421287935])) (.w [66173766786615527, 27558066705215498,
  46309850906384820, 46446532253188095, 30973036638376371, 36934336874970043, 30740766098342123, 1800091503367532]))
  (.w [30489669645240844, 66541962902108357, 66123069819999736, 30931393559643768, 1684104453340864,
  36860165248516095])) (.s 0 (.s 4 (.w [46408942699413503, 1534896330635904, 1811585179099728, 66143940406564243,
  27285290806810133, 46596102809385148, 30434692293193512]) (.w [46692135663042559, 1513257997113994,
  46471977642013513, 66427342597925076, 30238632656109550, 39317092960951423, 1855056400847455, 30693968117047872]))
  (.w [66299332094971805, 27431354362777178, 46653947130658720, 1724721427120127, 30655220074565959]))) (.s 4 (.s 0
  (.w [27421484990569184, 65951320351507276, 27652652963195072, 39703022180280015, 1091548941064958, 1344483536576830,
  66127791780985772, 46296929952333823]) (.w [66484308473638355, 46225019365014863, 1375970082684927,
  30708401082189292, 39963056643910900, 65942609536658076])) (.s 1 (.w [31207369814969126, 39896261297915583,
  1384955320150860, 66796915081082944, 1793303464902655, 46424728326979258, 65995934937667837, 55936600659231112]) (.w
  [46497506397064975, 27358266154347215, 66380070459316522, 1704174303576063, 39552395270139462]))))) (.s 5 (.s 4 (.w
  [46735777868477558, 2305337452564252, 1936433101411034, 39240679930766097, 55540524207046655, 66789636035134834])
  (.s 0 (.w [2430417330428555, 55465207660543999, 36155666464218974, 67036333376207453]) (.w [30752034985397113,
  36110023440465919, 66985754956350656]))) (.s 4 (.w [55741853500588594, 27985737115516629, 39264460251060963,
  66672605736217720, 55637366335283475, 2050383027372031, 67070486787964308]) (.s 0 (.w [27823117782515624,
  36180512346115581, 27938249961646497, 55540524207046655, 2217871229949939, 67262143519388525, 31486509333163193])
  (.w [2171264266457723, 27914544364144270, 55727455542604920, 39159038248374735, 36209323084349439,
  66607796177542541, 31301585147564565]))))) (.s 4 (.s 5 (.w [46618849870387315, 27405464761270271,
  66445283957255297]) (.s 2 (.s 5 (.s 0 (.w [36755445062464852, 27545478503933069, 36825505292012834,
  1925459834064382, 66335942199295325, 46516557399982079]) (.w [30573093373163981, 36929297042112511,
  66302351326269591])) (.s 0 (.w [1802340372029277, 30959773824276129, 46393265206063561, 36899731329988042,
  1767689809565503, 46413134587494399]) (.w [30795261732589225, 37000559139487743, 1412893726303032,
  46188384359971252, 66385290580991641]))) (.s 4 (.s 0 (.w [1380402277131136, 65568002301547447, 877706367101610,
  27547583178133760, 66136999796310187, 56236595150482008, 46354448154361855]) (.w [30881434095893698,
  1518176775484563, 46143548080259071, 66081826478111745])) (.w [56062469688146551, 39944091391592779,
  1749595587569686, 46471202545336319, 66715755803475701, 66279466614288649])))) (.s 5 (.w [27830700883312639,
  2677115412204255, 66710212228431442]) (.w [55910519939337741, 28031232529354919, 27957763195797503,
  66994483448527750, 46496314154148838, 46580332410344727, 2234079944017932, 66819659538861619])))) (.s 3 (.s 4 (.s 5
  (.s 4 (.s 5 (.w [66648134412086962, 3954876236389685, 1327343913739648, 29579290366093511, 36204597377926711,
  66229503301465431, 1060685123420159]) (.w [55829783660382270, 29634802446405410, 902080571113471, 39959413765590025,
  55974974035149340, 4314689874926960, 66077424823274840])) (.s 0 (.w [66384256417350657, 4381828962101759,
  1145759835619327, 66341715496384511, 55822444659932525, 29319731726915245, 55763836499838474]) (.w
  [36132219831451647, 29779045388404646, 4369321943630636, 56039299207137298, 66338082026164257]))) (.s 1 (.w
  [40101663334283592, 1629625167381834, 65761880145299638, 55983970990424063]) (.w [30096318397634628,
  39868297082734651, 27291951849804197, 46497746353153916, 65883726583016669, 55934149369790463]))) (.s 5 (.w
  [55161341298092777, 27881011064455237, 66890990735382799, 55702063532038960, 36180323465166847]) (.s 3 (.s 4 (.w
  [36744803836703433, 1960376585790130, 39328299285920831, 36280516462247935, 67471600059034680, 55766290710877100])
  (.w [2162884567748858, 55486374205252790, 27869404454637907, 39179381233118284, 36102326859071487,
  31137620410186022, 55679217981478080])) (.s 0 (.w [28021101141103407, 66674248647030442, 31217403292624028,
  55796366818934783]) (.w [39672097674864274, 36826839561544036, 66384115166598959, 36362498797993983,
  1698681360423497, 67553995543321263, 55815508384390439]))))) (.s 4 (.s 5 (.w [4274217181646710, 55966791121240063,
  27552139838286747, 65768944790543191, 66290266957269710]) (.w [40454331565089314, 39969035594254947,
  28741647585461894, 56095777579073535, 46323930485921665, 56231845517291628, 66016553759784754])) (.s 5 (.w
  [3369456310549239, 2987927030229527, 36263662114634663, 66973108810309947, 312832719197393, 55603814845120511,
  66560180392989806]) (.s 4 (.s 3 (.w [36645494974379998, 28237364253266104, 66789012625687576, 66355597874961592,
  142344568355229, 9054790964923780, 55907280054386687]) (.s 0 (.w [28536959753310722, 66379241411445109,
  28459674927214148, 46502346023038861, 55784665044330794, 42606075576319, 55850178356841818]) (.w [9034137289621503,
  28226751130205726, 66201876453717334]))) (.s 2 (.w [55628094961343251, 55884539487466660, 67222766659504028,
  288950881428195, 9027030637903993, 28075410939969535, 66638172935686441]) (.w [125433699960824, 66280829797126168,
  55854524052238245, 28179188478267750, 36333721850099444, 28253746426195777, 2731257372026622,
  175097226723327]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.w [66606700628472658, 55384200006773071, 46831446827350242,
  1348619730943999, 39006205876761607, 29777256512533791, 1131905830866627]) (.s 4 (.w [66225652840720021,
  46766941302896533, 30109305611367168, 29714932468544853, 39503048923117339, 993683633602559]) (.w
  [38934605750935593, 39283699862842695, 66464797013622838, 1213886089357142, 66704003871050766, 29773489521156700,
  1042279701910464, 46778378606346239]))) (.s 5 (.s 2 (.w [46750615937744895, 30597214200800563, 616584936647132,
  39184402735222067, 66575636969540852, 30260766272342928]) (.w [738184619098111, 30683040367318276,
  46605540274355406, 39175189389480491, 66489120304146595, 30320140633316994, 39444917458694489])) (.w
  [31399718375057023, 30341985441153023, 39593337707655035]))) (.s 5 (.s 1 (.w [55262218581917927, 31421295552268074,
  39208606878104626, 55442788171228553, 47013811533643775, 67065264928245230]) (.w [38577948091883092,
  963584502792191, 38857118598635569, 1448959584011096, 46974020518675893, 30187024151157155, 67123263114007117])) (.w
  [67223591825629604, 46841119488606207, 389670689265475, 39154731680623036, 39740680502339105, 66553920025259404,
  30992281775501279]))) (.s 4 (.s 5 (.w [930589245139538, 66583401718717445, 46711170958098431]) (.s 5 (.s 2 (.w
  [67452771169425314, 563871772321659, 30419365420376220, 46582665536602111]) (.w [685227258801841, 30748599103203543,
  39396260473948583, 445249704229876, 46523566786609151])) (.s 3 (.s 4 (.w [37154535772501903, 63101745197821739,
  617613211775760, 39654439628833692, 30641054322496105, 46406193920344063]) (.s 2 (.w [20999161916839568,
  31184762294640145, 39429930209702975, 46562255852011519]) (.w [37113912453310610, 39543528185311190,
  31283717684199564, 31020323717263, 46484259245916159]))) (.w [31387896223383348, 55839737130548,
  46413478184878079])))) (.s 5 (.w [28645578198281653, 501171143835647, 47167056030831405, 2736205023842011,
  46900314277575032, 66836221115808365]) (.s 3 (.s 2 (.w [63128361942212863, 46761061298208767, 31440124889588068])
  (.w [28161324399109333, 39195734771095191, 31272859699117752, 46754983165216824, 39483121449709364, 277832844443647,
  67327908070822005])) (.s 0 (.w [174959787769855, 2420854101561732, 28154050344711964, 31039007644261245,
  46179565196202016, 46609457117747915]) (.w [46497982711811715, 220708178021400, 30786326534071383, 9097221769265151,
  66909616041684377])))))) (.s 3 (.s 4 (.s 5 (.s 4 (.w [29723456884106132, 4285346769846858, 65941217556486729,
  66563612545016533, 39869943427256752, 894109111812095]) (.s 1 (.w [39156290167692713, 39806190885200813,
  66667052046314922, 458710799646615, 46750688021189718, 29837814759088574, 29357441497956351, 55629193639556086]) (.w
  [39280674422208139, 832278225347630, 39699726333239082, 66520939460836801, 29240860449197909, 561850441793535,
  29444513496124751]))) (.w [55963156431686632, 36605014667914124, 30221452699605296, 29979287620031368,
  562262758653951, 39899421880302334, 66227986379388470, 39650043391835765])) (.s 5 (.s 5 (.s 0 (.s 1 (.w
  [563205654296015, 29010971269447431, 67043341378020926, 29195344622992649, 67160644352189486, 55431672555896831])
  (.w [67171777489044476, 29196302793884422, 29077220217350525, 55287368274382101, 677917638000639, 67041003579205327,
  55406220566176128])) (.w [763312980635485, 29262620047705973, 66715960665031482, 36144795495694335,
  29580711154669346, 38859629085640929, 55429961907370832, 66960877712479432])) (.s 2 (.w [36146609149785625,
  847756469105623, 621498947600383, 29178499248043620, 39303146936899069, 66638515327174949, 55504281022521228]) (.s 0
  (.w [66598862893249149, 418707771752447, 36308238720162875, 29223659330217186, 55558239788584314]) (.w
  [66774990847448931, 55534695423988014, 29132461511810013, 39490747823413823, 331681807427694, 36279073353236479]))))
  (.w [55450300019646811, 66805983035860307, 30860680247416891, 55883445054310288, 333564340076543, 36305609726806538,
  39378257909451903]))) (.s 4 (.s 5 (.s 4 (.w [46402978481611391, 66220567271587903, 29517774288340343,
  29248046283454702, 40215807278479955, 3904915559394523, 714613838577663]) (.s 1 (.w [46831237902464221,
  39721602836338790, 28968008223293439, 29296131597411344, 4113823449600314, 29632023420340421, 55680602986508901,
  66423461211484797]) (.w [709613471751940, 39699863707238197, 495604866220031, 29336831355272870, 66520938211772127,
  46733028674797501, 29170136158016810]))) (.s 1 (.s 4 (.w [378575597338623, 66009252486664567, 65736584102939510,
  666738299717673, 29624019252549186, 39968351909160989, 46347771100626898]) (.s 1 (.w [55951280691258725,
  96688303767551, 39828372581196593, 29035105692763717, 29516669389878469, 46640397992122247, 66204907401642573,
  46432942953255155]) (.w [66341721165521422, 29102984158894994, 29359930728178871, 299076444206757, 133178345914367,
  39784322870021232, 46465454102686411]))) (.w [29415787451253179, 29520376554911546, 39850768542500904,
  39741505857893806, 271165755586575, 46472609864028336, 324012332810239]))) (.s 5 (.s 5 (.s 4 (.s 0 (.w
  [47101440329426365, 28982900473012845, 55552955710708640, 524192168542207, 66713558955762532]) (.w [454167021748223,
  29270311092905810, 66691226476576315])) (.s 0 (.w [55351500104192792, 28889826949899095, 67046708071162106,
  498765962149887, 3576368417999171, 55467905033809842, 66877107855367560]) (.w [458839946166271, 28909256369855454,
  66845361486981924]))) (.s 3 (.s 1 (.s 4 (.s 0 (.w [47039742533702199, 401791636781687, 29212114006305280,
  55661401766625279, 145525249422108, 46733170746930511, 66606561840469205]) (.w [29517081887784922, 279756989792255,
  66582717130708327])) (.w [47215301412668794, 55664785647062444, 66863089688885058, 36250418738093204,
  3611277859124192, 382011571175423])) (.s 0 (.w [46907038090575996, 29264952211626735, 422075026112511]) (.w
  [66662429033544879, 46912931522377532, 29287490956547596, 378369438908415]))) (.s 1 (.w [46735720234849889,
  29123182508752878, 3579941528632657, 260034499969023, 3218615657169692, 55809015810263419, 66524853480415411]) (.w
  [29141119077171153, 46746578615249333, 66439777088661862, 286422779035647])))) (.s 2 (.s 3 (.w [46630019688189230,
  28216023493078227, 28084494169593426, 39610183266972496, 66659474690640432, 55702025570456123, 316040873508863]) (.w
  [55778785727103715, 66482180472070917, 28184965070714981, 28417259670159176, 2965177088311721, 46623291107651307,
  134346577018879])) (.s 0 (.w [66273132859233901, 28639538332253864, 39648526745968166, 55757778890247524,
  28728941319470767, 55823923981857043, 132972187484159]) (.w [55791500320401019, 66327558811846097,
  36569485427771208, 106515188940799]))))))))
theorem root9 : check ⟨true, false, false, true, false⟩ start tree9 = true := by decide +kernel

def tree10 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 1 (.w [36508321527627775, 3498990434392933,
  66743173601857879, 3139999476983495, 27084445028979377, 1348172553427057]) (.w [36544728620418553, 3037402103434631,
  1296255489671167])) (.w [27278123758348638, 1526122448428590, 29753541053890249, 36566595643899903,
  1370846460630653, 36621677589951741])) (.w [27382109966944146, 2060833000084394, 27338160574643296,
  1948619810409137, 30173555089770168, 36830822284939654, 36809931311022079])) (.s 5 (.s 3 (.s 0 (.s 1 (.w
  [67311621054610730, 1973705546398943, 36326764670091263]) (.w [64040905265894991, 58513260146801718,
  953782399920947, 2135325342328991, 1019234163359670, 36325321561079807, 2246600228397885])) (.w [2121511971736785,
  22399800715978372, 1338263722126207, 36370195379388415])) (.s 5 (.s 1 (.w [67173289091672726, 27327015325304088,
  66879994122040825, 64000259179650436, 1130169991772442, 36349304658460671]) (.w [2746101840508763,
  27557564847777441, 1515006802561121, 63975427659530239, 47347170536321769, 985384670477704, 67054610677342821,
  36398408963741028])) (.s 1 (.w [27203952635205491, 27690264134233213, 66714380390765576, 2904292989326784,
  36449360216588287]) (.w [63839852011520085, 961622126835474, 2000355290992405, 27559112912861007, 63962671132604682,
  27420448576497855, 36494302754373631])))) (.s 0 (.w [36544536691867647, 27774463457017532, 1338108797383231,
  2203714608320968]) (.w [2119315559474478, 22407085234356517, 31177752223564895, 36623770248544255])))) (.s 4 (.s 5
  (.s 5 (.s 4 (.s 1 (.w [3167146860877186, 36767805253088116, 3545584969614377, 1270279527464959, 66322063934117013,
  66495922519967788]) (.s 0 (.w [3162749418722314, 66238018315115195, 57035310428247327, 36631673088070243,
  29283646136646007, 36946501833322414, 1140262277480447]) (.w [66385764854590211, 1071570356829305,
  57273699371643153, 37028871563902975]))) (.s 3 (.s 1 (.w [3195942079046996, 3535067955435299, 1344000655209192,
  66314363937374838, 36632772499996671, 66653427910455295]) (.s 1 (.w [1258803374850047, 29129372697351617,
  66582991349632726, 63731948020003459, 3293179219251276, 36711720174084407, 66502243189268596]) (.w
  [63795061381510493, 63602534278838099, 66509186522871950, 3270294059675283, 1231384303632383, 28930232303230405,
  36746703034237853]))) (.w [1429537973392067, 63503531012784127, 29266588157391607, 3137050856395276,
  66514830816265191]))) (.s 3 (.s 1 (.s 2 (.w [2798052172322259, 1084808594947658, 36632545826502914,
  27409587929874431, 3108940464803586, 66411948433014584]) (.w [63684545122967633, 27230650261971939,
  3352001589744996, 1040552838842243, 36713380446207999])) (.s 4 (.w [27377635937737108, 1031252800948727,
  66278425465249809, 63471766209342036, 3083792114976366, 1100569579664297, 36851918911307775]) (.w
  [63627960102917541, 66431945673222875, 63467629613187471, 1126285782236617, 3111827232325058, 36740936956379135])))
  (.s 2 (.s 5 (.s 4 (.s 0 (.w [3216076365084529, 29513581147819708, 36972530340054823, 1150915915437817,
  947970294984901, 63453159636336639, 66267021978063645]) (.w [1081477564391903, 37049899723784191,
  66256860399801016])) (.w [29266668351191202, 63509853204643839, 66398275267465563])) (.s 1 (.w [2947859393544191,
  66262252889903604]) (.w [63438522387791871, 2849802833234329, 37060435083662455, 46644926688483342, 966642020734585,
  29501618132157949, 63393114641632242, 66240082927740187]))) (.s 4 (.s 1 (.w [3136693866644506, 66176375060430847])
  (.w [63578404731873434, 3160139897748849, 29355252575883843, 1008409480272665, 66332988753097043,
  37082335316803583])) (.w [66366456316071549, 63573075123240959, 3067986898478179, 29224414097156400,
  36761821584529159]))))) (.s 3 (.s 3 (.w [2897350849516470, 27666985188668299, 27398393564376140, 46496565925423783,
  2308979706009936, 36873015790665727]) (.w [36975132933095423, 27550272482973530, 27605000535757753,
  46568189932617951, 63359977652824113, 2498513546367464, 36914915176170770])) (.w [63287312593472203,
  37077310074762901, 46544654976305234, 66013647416636420, 2516377350658249, 2865675212837916, 36958640258678783])))
  (.s 5 (.s 4 (.s 2 (.w [2629895233105918, 36587005668746032, 63725701081071615, 67373331050569883, 2222399228494407,
  66679403923677920]) (.w [29167919951324694, 63829055174082559, 2685492445572239, 2455969501611631,
  66684420492591562, 63675477266027513, 36570196713279348])) (.s 3 (.s 2 (.w [27782494470286198, 2636564844276230,
  63768375876124671, 63946910166015328, 67199334383584885, 58076891870791947, 67494552070641720, 66935175559266280])
  (.w [30818692690836735, 63772155447345151, 47280032811360718, 57829295860770343, 2985797014757672,
  67337047446844412, 36458599015322385])) (.w [57987969429551185, 66884601194795322, 36682407748861860,
  63863208754020351, 2787417652920545]))) (.s 0 (.w [31150745061977954, 27862807351672384, 36711937337196543,
  583777609622441, 2425813231329167]) (.w [36680632904400315, 22517654880822179, 27948577676116912, 67506303255447236,
  2398256819254784, 36781137850269695]))))) (.s 3 (.s 4 (.s 5 (.w [3546887150043196, 29349610312775924,
  3826301294569872, 29498804760192931, 29653210456522970, 36480971175886847]) (.s 3 (.w [29854359706778911,
  56166422307806227, 56067207252543751, 65096039411756831, 1583808026298223, 36654900171505663]) (.w
  [56210963261295255, 1184413573942816, 36710700386615295]))) (.s 5 (.w [36343807100321791]) (.w [2216213006850711,
  28207793144858327, 64415369966290284, 36254212247619021, 36518079693324287]))) (.s 4 (.s 5 (.s 1 (.w
  [2965039839337258, 3699033539393326, 65710869960662174, 66044777797315839, 29360403939280677, 28937088555991180,
  36599993309593599]) (.w [55857458836975271, 29067177767187597, 65701524124906702, 3552867348796696,
  29316698314795413, 900371184795081, 36660122851737599])) (.s 1 (.s 2 (.w [56511671628521986, 3234627371942482,
  36816116063928319]) (.w [28591292676666874, 2867870599728966, 65859581326206891, 56231576901201825,
  65598794545149846, 36769180661317631])) (.s 5 (.w [29314086818270537, 36821751061020671, 29357854657539255,
  65685104147175454, 36794146235780008]) (.w [65473035052054447, 28509865805164953, 36893562914209791])))) (.s 5 (.w
  [29049928804294577, 64103732851146831, 3022216642390928, 57799677151737929, 28581470140406684, 36439052295077887])
  (.w [55416898830381259, 28257205665949860, 66020176738795541, 2559050099291926, 36655862244179967]))))) (.s 2 (.s 3
  (.s 4 (.s 5 (.s 3 (.w [67070071919766332, 30000527881868067, 63761003068779667, 63721742775329903,
  1331783459143679]) (.w [66843091936338461, 36749875191868319, 948689347364124, 63733122784559103, 30111983748236898,
  1191891780948567, 29657678456918059])) (.s 1 (.w [1519065767842903, 30425687405647693, 1837292566987146,
  29889952307716758, 63564279030218751, 36855470667650586]) (.w [30871950656768755, 63574380793298943,
  36988819821644056, 21710956844638908, 1810560971399789, 30137755102420754]))) (.s 5 (.s 3 (.s 1 (.s 5 (.w
  [30821716451473350, 29768936581678830, 38546407287309674, 58337475867191730, 1340473199421125, 63989034115923967])
  (.s 1 (.s 4 (.w [38655810060548709, 63958270496237591, 63738998593002050, 2257236718454827, 1552336699306581,
  36485506661351423]) (.w [63954949255462911, 30300753864106623, 38615812075511486, 951583625057782, 2345266058202223,
  30491176318697449, 38542280667729865, 22430381154449897])) (.w [2051690905589691, 1151830105160150,
  30170603379443285, 1030868213582907, 38743014941673888, 22383789097293254, 63867538081054719]))) (.s 5 (.w
  [826150675463084, 31369754233604606, 63915091958956031, 29551036093466090, 38464638977298362, 1322382509226459,
  67023892715809759, 47322367987314429]) (.w [913637653496855, 67095360660943751, 38380790816154290,
  63902035258376191, 38687282041396271, 47264775753394482, 29967884878516187]))) (.s 1 (.s 1 (.s 0 (.w
  [27697661392586220, 2291663036389929, 36387253495436060, 63952339791837179, 30555634810887954, 887305883615231,
  63863822669929244]) (.w [36339628572074351, 759054806723459, 1205217999055434, 22391211035689550, 36610932225067720,
  63892070934249471])) (.w [46815418648652649, 1188865894727980, 36767325540911957, 599803085486645,
  30556734988944674, 63849877175533567])) (.w [67366184094161164, 46485290368213051, 63770025143566335,
  31038526819689774, 30318278503930271, 1204808348667612, 47204579342114870]))) (.s 3 (.s 0 (.w [36558798702319190,
  1873222932952679, 63639939174105087, 2129670821810644, 30376228736696760]) (.w [22127259882422548, 1224479414745496,
  36511688781987839, 47362700430418409, 30462250962236248])) (.s 4 (.w [30730114124934710, 63674092754042879,
  63692756445185176, 1925396656164482, 36614724998431024, 30870095659933190, 1860924751813252]) (.s 3 (.w
  [2218618349149867, 63742963252183878, 27725636245182443, 63828849015652351, 31010695668509447, 22264835856984934,
  30616039815958451]) (.w [28110738367364961, 27866794356544208, 36599246977262040, 63797581653737471,
  691732011523138, 2111341513211202, 31448300637956106, 30718225717835077])))))) (.s 4 (.s 5 (.s 4 (.w
  [1016223621971967, 29375044054910508, 66126554101018494, 37097892771070975, 63368284231445045, 66358483407106527,
  29531860713989786]) (.w [29245370990889472, 36918110108705181, 1247001093043260, 46813907847514065,
  63488575664006174, 29514673087407984, 66515026778029268, 63598982365970431])) (.w [63354753326848467,
  30830099899988760, 54097417086583931, 46748916592474058, 29936678176733058, 36999184749953023])) (.s 5 (.s 4 (.s 2
  (.w [66699263734652155, 27750438481074679, 63733947418279935, 46682241860244324, 58382624479970919,
  36592367296971490, 2467790633466533, 47004133503344402]) (.s 5 (.w [29033576164727984, 47102189552452345,
  57829639124922293, 66919920385424636, 63783975197343743]) (.w [2721707083699228, 29335110526934148,
  46997458848326151, 62609589583160, 66784405437187944, 63685500187181055]))) (.s 5 (.s 2 (.w [66795401476343996,
  2747281103442880, 738646003548890, 67182705623844508, 63918459213316095, 58123348066464314, 47167447922478503]) (.s
  2 (.w [38217792815841590, 63779989467693055, 3015416461328561, 66876903098483864, 57979516891042610,
  64005894786822566, 67473180644383789, 47217096539419744]) (.w [268487302381998, 57882484219949126, 79674286579763,
  63957226632595805, 67295197367478175, 67061963660454072, 3063450838064972, 29176784085213159, 63890696544714751])))
  (.s 3 (.w [47099506768135773, 569298217281833, 67028771996743777, 2755860317217695, 376611737218993,
  63759579783102463]) (.s 2 (.w [464714351825917, 66955518567077348, 2727285307915709, 66675210624999569,
  58259342764770316, 63654920020033535, 279201989645421, 46993085997279789]) (.s 0 (.w [63752913993859071,
  67105050858739841, 306567573239864, 29334834643705489, 2803698200420999]) (.w [58152276863761239, 196400264511487,
  2902302130843171, 66771350054565790, 67015783683181515, 29221105201370338, 2746445785191648,
  63750351067102155])))))) (.s 4 (.s 2 (.s 5 (.s 1 (.w [36760669817170954, 362506425785724, 429376616454304,
  31481835439524630, 22253084948120956, 2209888062638826, 63526345879060479]) (.w [433300275207223, 46883317455387846,
  89374208655013, 30952626814262917, 63480991024414719])) (.w [63328502505537535, 192009782254620, 67531592437268373,
  66904389342943859, 2273046999265308, 36981408915264150])) (.s 1 (.w [229339768572083, 9035797571317003,
  2225001877145506, 2611413951990225, 30977709772210259, 63479822793310207, 36846456443719021]) (.w [2132024124399955,
  30847417536910817, 9094770101612405, 46709659872416766, 219514120438120, 63501469428482047]))) (.s 3 (.s 5 (.w
  [383470596212610, 67283789497866958, 28052756602744991, 31465480346013887, 2350550000603991, 320065079168077,
  36816879818471525, 63630112288931839]) (.w [63502431501156351, 2505454946495480, 28172322830495867,
  36819594961955039, 67317943241084355, 22126434597297519, 30936960883720524])) (.s 0 (.w [63588764641476558,
  147815594459135, 46883867653098213, 28248522014241018, 67110616968815419, 2506143282759699]) (.w [2564343101359697,
  67295059648630117, 2353234485089487, 22363997840419275, 36798061109664575, 340073077461180, 66905696002611122,
  131941395333119]))))))) (.s 3 (.s 4 (.s 5 (.w [36421941145370623, 28863354457144970, 29516414532369882]) (.s 4 (.w
  [36889577184559103, 29376551970842400, 899202105448768, 1341473171900056, 56252004780018356, 29913600042584149]) (.s
  1 (.w [29911598451688606, 29557622773776672, 28772442548105944, 1920093734026519, 39751881868993103,
  36709325997080575]) (.w [36807388690382847, 28402871603957458, 29253546469595511, 63541618574235750,
  39786379814853999, 29894765603968763])))) (.s 5 (.s 2 (.w [29783301206482140, 353116992695666, 63877296246751231,
  30224406651634956, 64235559480441527, 29325836580863846, 36398312960890797]) (.w [29306192140547934,
  64161476860788753, 369781453258725, 29647302218812853, 483510238314495, 36341710351964962])) (.s 5 (.s 1 (.s 3 (.s 0
  (.w [2201981030548200, 36434043534425540, 55785854483268253, 29868247722652733, 28159588591231350,
  36490935500013567]) (.w [223224171861159, 30366656619719274, 36504335797977087])) (.s 1 (.w [28089926825887897,
  30437918232947726, 36559586257272831]) (.w [63690795428540995, 36645041554136391, 304210753139960,
  29827348230942225, 29986989432156519, 28259202856531365, 36565702290702335]))) (.s 2 (.w [28281108190009139,
  36794762022419550, 9016217631806062, 63801292505481215, 30146280984597597]) (.w [39817095870843631, 272197847351295,
  39236004275820925, 29745372981176164, 28403558249859380, 36487952072697429]))) (.s 4 (.s 3 (.w [28339858158965087,
  2108731928760540, 36539795047972863, 36621716464236721, 1976660110744570, 39382793532504131, 30701252388803267,
  30517495128395293]) (.s 1 (.w [30243307373728421, 28331223873123961, 30586352500718137, 39678695370313604,
  36687267045048319]) (.w [30264610680596619, 63486233166385927, 39560224538841284, 30629783942105981,
  263473933197340, 28307385033127194, 36688022959292415]))) (.s 0 (.s 0 (.w [36526625877187844, 2252904394477105,
  39291529729690679, 30229360777142649, 28274628703027199]) (.w [36414328135987720, 2078092792207056,
  30212732428242430, 36606922926139794, 106996225277951, 39284451996817950, 28404088483819249])) (.w
  [36609137685919186, 2034380804955511, 36345645208019471, 9024172965494783, 55742974969382987, 28239655546841087,
  30558453301799937])))))) (.s 4 (.s 5 (.w [37349178705603859, 29982926815657078, 36684449546502143,
  29299354621372460]) (.s 4 (.s 1 (.w [40153683912940810, 649205503025998, 28460872393708590, 29387416262317199,
  36930259114786815]) (.w [37014577912741887, 28420557011754500, 325497681897770, 40137466570176019, 9073739961819122,
  29764216536817025])) (.s 2 (.w [28609022072599105, 63398516947490709, 39867605175371198, 9187461234700233,
  29218712492842499, 36871984998514687]) (.w [39510676617668677, 40137466122508211, 28408704157913990,
  29104029680804970, 36827523497066495])))) (.s 5 (.s 5 (.s 1 (.w [36426505893720599, 57931069065710941,
  63911312387735551, 282052874062725, 28924947849404846]) (.w [29215883898236330, 24432197834177, 63949589136277503,
  233044328714122, 67319935940043347, 3093545032217565, 29010212790699870])) (.s 1 (.w [364694263037951,
  29300626143380617, 28814836044276821, 2792214556063547, 37895837166628931, 63939946914061519, 36535588882398728])
  (.w [3080556875058037, 63733119171092385, 29074395225324222, 254055905492991]))) (.s 5 (.s 1 (.w [28355464869208881,
  2667418131287813, 63539148781221180, 36673636626477230, 28962309891627049, 63734819434091787, 196950020325375]) (.w
  [63648576766424693, 63354483650948880, 39689621129763228, 46847583448548082, 148090472366079])) (.s 1 (.w
  [63493146876843495, 28185827004262683, 30751828824034191, 28650466372896011, 36788484266999827, 79164837199871]) (.w
  [39814209776960200, 28473933901352296, 30543540740748705, 36908069121981505, 63546888513039832,
  41025527611391]))))))))
theorem root10 : check ⟨false, true, false, true, false⟩ start tree10 = true := by decide +kernel

def tree11 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 1 (.s 3 (.w [1334675877909950, 36358427367344918,
  29900257085238667, 18050544954245119]) (.s 2 (.w [27165427629031423, 66733211048728740]) (.w [18058363376421556,
  29765362851695684, 3526960366678874, 27115640601821406, 3772493203269557, 66753826536646295, 36380297142468607])))
  (.s 2 (.w [18215615186011384, 29874355682260631, 2088731539051982, 27123577467699199, 47000280058137540,
  66853607777367517]) (.s 2 (.s 1 (.s 4 (.w [30077348860019801, 66648754762941516, 3694084515190871,
  46850603185886623, 27040770498232319]) (.s 3 (.w [47070174575397309, 18050652939177880, 18210180298702847,
  29860269288352272, 36351427209175893, 66852370027664524]) (.w [47056630931109993, 27049429152301055,
  36398037190449459, 29879024753557909, 66878071195504278]))) (.w [47037470906348045, 3579736180396717,
  3194700161052211, 29661219711112963, 18063120618487807, 66949336571750791])) (.s 1 (.s 5 (.s 3 (.s 0 (.w
  [18150875390279679, 36283929569914176, 67021007003277763, 47155583371567526, 3724115418192654, 29646965490802272])
  (.w [36298894627477689, 67084778150234925, 10106161126703103])) (.s 2 (.w [18112323763830783, 47115997631695243,
  29645660145789883, 3611416588053216, 36330107391436588, 67017434429977161]) (.w [18111086813249535,
  29687371301187855, 36346617326427222, 47156886663146432, 29598306201066422, 3626535236563426, 67029460347530620])))
  (.s 4 (.w [66692464722945695, 27029088187187199, 3670035941695153, 29834865217363843]) (.s 3 (.w [36368477392470015,
  18072939913529486, 67087595807638122, 47165759321943650, 29697750050842687]) (.s 4 (.w [18089983337963711,
  46961664212195547, 66672392747795095, 3786444302729845, 29765368082842848, 66931053243962187, 36473274594492415])
  (.w [3866501854291086, 47161492759429233, 18114772216536100, 47000353600128707, 29660225456802172,
  66877451971911671, 36430874677346303]))))) (.s 4 (.w [66847017508867797, 3827062988928854, 29832567960109055]) (.w
  [66955521406505271, 47167258132618874, 3885606564947656, 29545578016179550, 36337883244981865, 67066090940563482,
  29621874044436479])))))) (.s 2 (.s 1 (.s 3 (.s 0 (.w [30203792357742692, 2159310137578443, 36522305308013429,
  66659886322126295, 27119797896478719]) (.w [36433898334322687, 30030970492370223, 1724527113002392,
  1165850260137449, 36709399759725906, 66358969196212837])) (.s 4 (.w [36739872791517505, 66712318679130552,
  30020378689485967, 46671663259290207, 27227962352861183]) (.w [27202659089136619, 2274413349194934,
  36623426651160575, 27115563850941203, 46828689883143841, 66595496116255930]))) (.s 0 (.s 5 (.s 4 (.w
  [29913729953971981, 46774476773395615, 66471321112247374, 27144811786010623]) (.w [46869040498959542,
  29932562282762554, 66606973610273525, 2297028736584327, 27102274429911039, 66772792435891212])) (.s 4 (.w
  [27125843667142148, 66423561254812100, 46733710946467839, 30105122602682075]) (.s 0 (.w [66573507042504194,
  36458733328741801, 18070543759212244, 27110726925549567, 29987746182750493, 2278207565851481, 46792802963381388])
  (.w [29997997176611602, 36613324888080383, 2097546076352203, 27257737086765284, 66273756338867698,
  66694870571911789])))) (.w [30079076770853215, 2190993512591610, 27197176027283455, 66598320683605016]))) (.s 1 (.s
  3 (.w [2250977726702160, 30202967138837037, 27077123101425663, 36501308398611267]) (.s 4 (.w [46756185177431545,
  66509733841973743, 36685239490866825, 27192434383388671, 29951729208251182, 3401477711168473, 36614729104862283])
  (.w [36574505317638412, 3079251164495220, 27144390060288992, 3067775843559625, 46850405611172883,
  36570993690411007]))) (.s 5 (.s 4 (.w [66466513012946227, 46777904798665721, 36636996528155408, 3488065359615123,
  27112925948805119, 29846394230312778]) (.s 3 (.s 0 (.s 0 (.w [18014465881239559, 36375967815434239,
  2376872223910860, 55719128030510051, 47007374163474963, 29792031659544383]) (.w [66862608621054591,
  2303480878734622, 27066527056411896, 47038907818836193, 36365453735493631, 29832646628821090])) (.w
  [66884942645228866, 36432228804852059, 10190067607797759])) (.s 2 (.s 0 (.w [66617348197933287, 36463791306702847,
  3354816466629679, 66849070226082819, 27104185035093733, 29720286537313681, 46904300471348201]) (.w
  [29956270596289849, 36516842742743039, 66758295296104743])) (.s 0 (.w [47025150507001775, 27042867473585930,
  29722210237873371, 46912197676960982, 3351449656815276, 36499319276175359]) (.w [29878617849705722,
  66780558928574147, 36513887805243391]))))) (.s 0 (.s 0 (.s 4 (.w [46785869029310463, 3494250339569418,
  30000744376776175]) (.s 2 (.w [2618629002736110, 36536427793612799, 46810448648393137, 29887480147742735,
  2671066871905689, 66557632159287508, 27103028744575671, 29917786712455807]) (.w [2920731331930977,
  46763481760384612, 36527906578497535, 29928310960355660]))) (.w [66762486534169708, 46657864900898687,
  36490660622106623, 30005343207536440])) (.w [36490385744199679, 66702564504127109, 46914800153890096,
  30056062540235246])))))) (.s 4 (.s 5 (.s 5 (.s 3 (.w [27268987880472575, 36659961448989794, 30130683057702387]) (.s
  3 (.w [27321008524361727, 36704893988316292, 66429606784103564, 30205858579376489]) (.s 0 (.w [27373166607204351,
  36775844836911707, 46693858652713280, 46625374664885677, 56147874993393517, 29991796637101545, 30214236277326241])
  (.w [66220013078117722, 46589341689094339, 30271001713849853, 36763545664225279])))) (.s 3 (.w [1849859594256383,
  30245702105214594]) (.s 0 (.w [30299380785424457, 36796044920014791, 46551992104066909, 1977961014288357,
  56125552967025817, 27400585678422015, 30340546126729099]) (.w [36820170513055743, 1931922596928756,
  30414215974159971])))) (.w [1961279043188207, 36882361639501823, 46467933615743050, 56186563085578936,
  27519078991932611, 30484790251391944])) (.s 2 (.s 0 (.s 5 (.s 0 (.w [29931526354433553, 46666640737173503,
  36630035260562653, 36734520746652162, 30175549750291132, 27301257835319321, 2087386882703454]) (.w
  [36627481100287999, 1861918535596721, 2113330537329717, 30102707464482957, 66300690472905990, 46639272445876170,
  30211695016874716])) (.w [46392144050099605, 30551998221636022, 1959192281743359])) (.w [66400130739463574,
  1559389752693353, 1874211119789848, 46468817343119949, 30039555245210061, 36694207712198655, 30697336534758657]))
  (.s 5 (.w [29970767195924110, 2471852362920641, 46689003353600770, 36737638421495807, 30199808592142792,
  36641253580512158]) (.w [1984959929784667, 56197341565446717, 36821613622067199, 30595447520441799]))))) (.s 5 (.s 1
  (.s 5 (.w [66830929577905322, 36282333962286815, 3071898837987116, 18128816438247423, 2870005366769146,
  36226398170786005]) (.w [55718166048404124, 66618791775860021, 18080449537448529, 2627707218696729,
  66971803832119673, 1703088320526303, 36385932139560959])) (.s 5 (.s 1 (.s 3 (.s 4 (.s 4 (.w [18193275307425791,
  36307847160061293, 29608067902081140, 55615461331445625, 66804196307472057, 55502319773398070, 67039149614291237])
  (.w [36259625741320191, 29749282226013685, 55485641369179638, 2454388065882987, 67198372489372555])) (.w
  [2740189134847999, 67425290676577346])) (.w [36370264098865151, 29715128233703095, 19538734092558155,
  55665611756417549, 67162638598877053])) (.s 4 (.s 3 (.s 4 (.w [18185097536292815, 29624971596271815,
  36285233734129037, 29523417159505883, 55587940645994495, 67000942682370308, 47149053112609448, 67129721482303806])
  (.w [29783023471001020, 55561002611113983, 36271044355336111, 67291762688476627])) (.w [29658171094317529,
  36354183741308927, 55663637563430531, 67141131056288650])) (.w [2799631482224639, 29810690646219086,
  67449138242838800]))) (.s 1 (.s 0 (.s 0 (.w [36316527816703293, 29632187275300474, 66989121027244098,
  2292895499063104, 55665250057322495, 66836153210423837, 2636918618979252]) (.w [36441174845192402,
  29992839541236212, 36214683203534847, 66771630223896407, 2476608454442972, 67313408043659281])) (.w
  [36447161193332735, 30033780572860062, 67215895943005899])) (.s 3 (.s 0 (.w [47062054898362641, 18140990031111766,
  2324986659842981, 55572341324775423, 29973313827941416, 55682983419603512, 66908034186659834, 2790015709124771]) (.w
  [30474410617601899, 29437637609303130, 36376105254387711, 66655557078120421, 31491594245422877])) (.w
  [55682292230494765, 55831345032593407, 3107153011140743, 36369916971418122, 47019672511770265, 29937100212865366,
  67338082122691519]))))) (.s 2 (.w [46876482757077522, 36547354190413823, 66709441730575552, 2289113846680850,
  2082442194061543, 30485412862919461, 31054539152351498]) (.w [56010020634651817, 2293042555211241,
  30274436564050772, 36596282457849855, 46854534063060485, 2605844911144127, 30835598757380355])))) (.s 4 (.s 5 (.s 1
  (.s 2 (.s 4 (.w [3174223233581562, 27288710370295807, 46610225575054292, 30105247530696235, 36811728038873103,
  66431259447931179]) (.w [36742743793656794, 27197588344143871, 2750431886495334, 46699361707007270,
  66541965816869418])) (.s 5 (.w [3579244791522930, 66582026131603455]) (.s 0 (.w [30297663175554693,
  66718297135741736, 27258454137100367, 66521624793920176, 46678947015065624, 36744716527599615, 3116093712037454])
  (.w [36728979767427071, 30178640761645890, 66375669571821594])))) (.s 2 (.s 5 (.w [3726230429460666,
  66671773768220671]) (.w [66407963127044587, 30224477077565701, 46677064336403932, 27297300304887807,
  36735320436353040, 66509115792093874])) (.s 5 (.w [3774051088597345, 66670674256592895]) (.s 0 (.w
  [3264734345678848, 66509460729194001, 66872641711129761, 30206750168523097, 36785879494164479, 46734854479082799])
  (.w [30074816603389576, 36679158146793471, 66466589706496927]))))) (.s 5 (.s 2 (.s 4 (.s 0 (.w [36923936922927103,
  2787606988297198, 46589761781126594, 2571210626251614, 27386068872109188, 30244887150175693, 46502650639744071]) (.w
  [30474344173837304, 36896449132232703, 66226826211864579])) (.w [36767874991259647, 2269602562366542,
  46588012662712496])) (.s 1 (.w [46641575890852666, 30307626739490479, 30450632158138917, 2725554272741109,
  3008748782550280, 36823537767415807]) (.w [36789796504338431, 27332073714815344, 2798813174822668,
  36713666165754838, 30158713059279539, 30453243526939195, 46580574207296666]))) (.s 0 (.s 0 (.w [46462619065098544,
  27570395807762005, 46428115433422847, 2171139146404535, 30508012348359030, 56286304102449106]) (.w
  [2080974498276708, 30463416610356250, 56379454585579853, 2458798788234189, 46254201356111870, 30882877579970866,
  46386984401409304, 36952799103156223])) (.w [2364640003921208, 30612603826932868, 31437580310694981,
  46505860144929426, 36956372515946495])))) (.s 5 (.w [36520265920513357, 36697297608474125, 2853745640455331,
  46872593008951295, 66864403164241640]) (.s 5 (.s 0 (.w [36739974883704831, 46853314036355844, 56040393602619631,
  31387896811796682, 2630187770014754]) (.w [30827560922716106, 2577713651224980, 36611744340115455,
  36777996311252455, 67028230018732001])) (.w [2501279747107368, 36829378922938367, 30473790683739377,
  46558483896808515, 31437856122748281]))))) (.s 3 (.s 4 (.s 5 (.s 5 (.w [3767958791206495, 67036193457615192,
  3907320886073167, 29473451985243535, 36330681680265215]) (.w [3428002658663983, 47035528717175271,
  29789624052664436, 55728753708320180, 56034755113132085, 4051563515825119, 36448741741297663])) (.w
  [30018669774394819, 36603429283430399, 46789926163514730, 56074470351369408])) (.s 5 (.s 5 (.s 3 (.w
  [55333134186886474, 29470558786062767, 47210907245475396, 36180392184643583]) (.w [55480260189041513,
  47138342438062161, 3396322882784009, 4305344102202878, 36246019284926463])) (.w [47041991973574435,
  29847964338578827, 3258886332654372, 36409915236941823, 55668909479656265, 36315397925618142])) (.w
  [29834974390229848, 1934935922545489, 2612098018789182, 36393285123571711, 31100855851566815, 55893440674919162])))
  (.s 4 (.s 5 (.s 2 (.s 0 (.w [29528287465462957, 36595114226745343, 46869922835864716, 66709707628855906,
  3113198704675596, 55738780831084784, 3525930580682863]) (.w [29998255885572793, 66928372891553825, 3895364896154416,
  3390276086837423, 36678058635165695, 66378759895835652])) (.w [3455972989164897, 55974361558678897,
  55812254752935142, 29514892400758771, 36537389866287103, 4007858836957925, 66296641369375182])) (.s 5 (.s 0 (.s 4
  (.w [65827983005268179, 29815686347909179, 36852885157608656, 46713806016973754, 3015624536593737,
  56255344204054527]) (.w [2851515308756489, 46552154088931327, 36742801051249310, 66220702513593221,
  36718647989043560, 2778264042763678, 56093686663679516])) (.s 3 (.w [56075792018726446, 56315615166149110,
  46504078878325730, 30031445370614044, 66006161974081525, 36710013191847935]) (.w [66117759725281305,
  46452626555474355, 9165614514500947, 29739799826316571, 36801135217999871, 56176598411555502, 66003822967561702])))
  (.s 0 (.s 4 (.w [65739459080220105, 30071100157733558, 56341862025265151]) (.w [36832246297309848,
  46502490510433196, 46457108132549602, 9246181142590947, 2563522348658869, 9179528706272329, 56233903727312895])) (.s
  4 (.w [37167791589505875, 30127377887936563, 46286812696327864, 65721260276706726, 36863257624969215,
  56373993642142255]) (.w [36980717045361682, 46410627527580990, 46137707926925928, 9162505272164351,
  56196194883245090, 36805251808878895]))))) (.s 5 (.s 0 (.w [210423336778984, 55874500863983615, 36412545622471835,
  30353461892075981, 2897354027371805, 66796919120405190, 3169903068233531]) (.w [2818118177564662, 228289240229069,
  3200749274968936, 66517088521302521, 36371775927353343])) (.s 0 (.s 3 (.s 4 (.s 0 (.w [31120233981278157,
  2896536841347678, 56018743045652479]) (.w [2699998946914727, 66767641406845710, 67313889652076564, 62134004420897,
  2891922094182066, 56039358888673279])) (.w [55696117836320270, 31180638496997472, 38414187495423, 56005087919327286,
  36528622901400450, 2803214151692572])) (.s 5 (.s 2 (.w [68426473684172, 36675172417142783, 66396073747099977,
  56089072591521877, 2768384023362212]) (.w [265806936014847, 66358967207285342, 9184533820964218, 56025661452029940,
  2814283266499972])) (.w [56273771604486271, 9101688535252991, 36540830409983466, 46631462079327364,
  56024245505509275, 2631413765771237]))) (.s 3 (.w [66893119886753601, 39857296506879, 36666470701936740,
  67179405517818848, 56086502278325945, 36578057112041903]) (.s 1 (.w [7421703487487, 66102365573076393,
  2578980461277914, 56241948289240339, 36621766382053200]) (.w [2662748019664419, 66939849882294272,
  56188002088918492, 36738495359002174, 9160546278497984, 66634736362050798, 9045269844852735])))))))) (.s 2 (.s 3 (.s
  4 (.s 5 (.w [66941574382241367, 27075968428464466, 46880608849651498, 47132266745004246, 29851328377257983]) (.w
  [31180983324781078, 46806003835994111, 30266352214667264])) (.s 5 (.s 2 (.w [29988259419429861, 47102638888162691,
  1635493507359778, 38977290161550955, 1726037687638034, 47000479955156991, 67450645046895583]) (.w
  [67196657242424713, 31495030177625869, 47078212556488975, 29962982792134317, 47181349617926143])) (.w
  [55970916281029270, 29608423037333975, 46901523908657151, 30692262896909329]))) (.s 4 (.s 5 (.w [36656000931247189,
  29653596128948226, 3614988440977592, 30231902217789579, 67006854264101200, 46826069923201023]) (.s 5 (.s 0 (.w
  [36659050289893263, 9156046098582218, 63552686620575640, 30159196117182005, 46663273482813439]) (.w
  [36944209168564223, 9182646976805060, 36638776530052843, 30203518389692413, 3091964840912437, 46636739519613503]))
  (.s 0 (.s 1 (.s 1 (.s 0 (.w [56145543689470392, 2397032650667500, 30496269023215546, 63289676001181695,
  46549127713478516]) (.w [9289296942537866, 30978123598278740, 2404083647458887, 46525490931957759])) (.w
  [9253254733941475, 63249062790430719, 56202159859756882, 2384238517817000, 30568694633537524, 30400812819655288,
  46574245900701203])) (.w [29940184140840305, 30785501818589374, 9248010246771407, 63259645589848063])) (.w
  [9057227033804799, 63239173575703550, 66230320104532458, 36908249458110754, 67480327351302021, 46539210070433502,
  30603467241375115])))) (.s 5 (.s 0 (.s 1 (.w [2903199259918640, 67190743325598708, 30855664407999271,
  46997937334517759]) (.w [29460318231037332, 47311299610310769, 29044013086371719, 31508636111420333,
  144998095912959, 47046691837578543])) (.s 3 (.s 0 (.w [36667339579175522, 46983663524069762, 29869003600239784,
  29695061723755154, 128230543589375, 67112817958272893]) (.w [63785519272802161, 36682868764800651, 129742372077567,
  67081619043262110])) (.s 1 (.w [46920569961517808, 72980084293631, 29490764327072073, 2890137216969560,
  66885631315946089]) (.w [63583933476337310, 29480655519743, 66972147793823755, 46926548016760409, 29648886079719096,
  66912154571249146])))) (.s 0 (.s 5 (.w [29903417873998559, 9088341625664090, 46643728097205253, 30262013940221963,
  63447667851946092, 71554324593959, 2511165860332504, 46867232889765887]) (.s 1 (.w [2495218691611032,
  63329464578211839, 30677892698209575, 9181795467056192, 2359907587299324, 46571831878251976, 56227790062277928]) (.w
  [2686589742389150, 46539926033868212, 9060892283509249, 9265865436358188, 63360044745359359, 31006366260679852])))
  (.s 3 (.w [138932730196395, 67286057546973208, 36738531774693375, 46835104072177564, 30434140540469216,
  31094327040589623]) (.s 1 (.w [2806643219743614, 9041170454576936, 66849208944533270, 46778612822557006,
  9189030990184447, 36695791282425053, 31380268312500395]) (.w [46826769338160823, 66615836508815195,
  31200154290671702, 63586346880599456, 3848290697215]))))))) (.s 3 (.s 4 (.s 5 (.s 5 (.w [66757953989737695,
  36183049414135173, 4183093609374766, 29553154567700479]) (.w [55796168700689227, 3918522623540288,
  29571032856536214, 36516430425882623, 47017660541981665, 66591990474563108, 29722342570960396])) (.w
  [39969035830742418, 55899941284248570, 29366031926815816, 29692383112666054, 63600029619268973, 36737775860449279,
  30030828283102983])) (.s 5 (.s 5 (.s 2 (.s 0 (.w [29340338485730345, 3422369601484461, 36288006885212159,
  36114807868692459, 29557492651149232, 67480533426608727, 47304788862003509]) (.w [30966302091215755,
  67149717780858380, 63936399163433535, 47139644252359074, 29602635025644655, 36276805610504191])) (.s 0 (.s 0 (.s 0
  (.w [55415943812995367, 47345182342625738, 29208325573689061, 36205337354698751, 535971608222504, 29120312854951883,
  3529847173784536, 55493056420345189]) (.w [67229432375189366, 29335248433429750, 36186783095980031,
  47284362269459389, 520026348655532, 3566680142171219, 29135770357653226, 55416557153212276, 55503424350309358])) (.w
  [55555715356175712, 420649330973641, 29229496148080808, 47192211988627298, 67107043248926251, 31403838872712701,
  36204650159931391])) (.w [29166063357491646, 67289012225503037, 36219768444813311]))) (.s 2 (.s 5 (.s 0 (.w
  [47163699566528551, 3361828309503336, 55624844056168201, 29194922379464885, 36338103383752703, 434113987170418,
  64088609571142961, 29773341342389209]) (.w [29724542650182352, 46966948347334037, 31230734689845518,
  36347380513112063])) (.s 0 (.w [391782837205774, 63813357448419963, 55673995420167911, 36414725600313343,
  3192298544893918, 29879652205988659, 29995983958248649]) (.w [47201900124579208, 30282269539344754, 299962185071220,
  36409296761651199]))) (.s 4 (.w [236629412909590, 456030621413334, 29339860913354295, 47105286338827907,
  36510687120844631, 36324496927358975, 55655039383252550]) (.s 5 (.s 0 (.w [36317693699162111, 29295467433760975,
  47272335514007196, 3387391671686220, 423776530293877, 29454615833103159, 55511136533700448]) (.w
  [36238528861962239])) (.w [36340212752693615, 29956196730062064, 63810926922913216, 343803542110207,
  55587704736337102]))))) (.s 1 (.s 0 (.w [39696769853350803, 29875867607089278, 166521231717648, 36592654152151862,
  55696654858190847, 47152832345108059, 30444316821974193]) (.w [36499250556698623, 55821186761373360,
  292427380447990, 39690652793686823, 29466638512460784, 30540793932004897])) (.s 2 (.w [39586063075771288,
  182999966547967, 36609820525509330, 29862671145229832, 55797750995405638, 63646116923609866, 30377930913869618]) (.w
  [39450204296836253, 29907062536946226, 39939073218593700, 63698930641513821, 36584877385749671, 281200098803711,
  55876363432475673, 30312095722432867]))))) (.s 4 (.s 5 (.s 0 (.s 0 (.w [3911239922387155, 47038495282209165,
  46817669970476401, 66742901305285229, 55909066760781823, 29646158006560021, 29397152573231024]) (.w
  [29663227818434225, 3938244857609998, 46781640515491514, 66491457064197202, 66674738217948037, 55960461901977260,
  29427672803180543])) (.w [4348568765350766, 66371473222000898, 29771140676688179, 66769493974472988,
  36537321146810367, 29458067576024402])) (.s 5 (.s 0 (.s 1 (.s 3 (.s 1 (.w [2915565939976, 46620255090376703,
  348896061328277, 29903015301583662, 66281723624401830, 56097674039278834]) (.w [46646085316891357, 9037023507644415,
  39867879893872256, 56010936939174087, 30543539882182380, 29811210807827773])) (.w [66224066909965457,
  46510683653459895, 9093106140457143, 25343986950365, 29867000251186883, 46597302785146879, 56144252241864874,
  29637754906972943])) (.w [39754081164810813, 111600430219263, 46802300406292502, 63409706327203341,
  30430977793830558, 29653018499616447])) (.s 2 (.s 2 (.w [9315842186951561, 66324879647958548, 56126776526027067,
  36791102174396415, 2565371422261725, 29908925357843770]) (.w [9264316580287191, 9039750167235735, 36760453287772159,
  66308388107640429, 56097786749783106, 29812244255638293])) (.w [56024745776054453, 29881712309051693,
  66020388931056758, 31928996494636, 36659897034599801, 155374736900095, 29715885359055890]))) (.s 2 (.s 1 (.s 2 (.s 0
  (.s 1 (.s 2 (.s 4 (.w [46268273930534911, 56366062818687565, 30247709213124418]) (.s 3 (.w [36831336334097101,
  30923216967295912, 46705328228770950, 56211776055803903]) (.s 0 (.w [2496376931728120, 56215212548568365,
  56259832085967354, 63236336797075281, 9216587500355583, 46521271779753208]) (.w [56262025203091418,
  9177690491411795, 31185379844578362, 46494979484286975])))) (.s 4 (.w [46229103828795391, 56347581565956968,
  30193285687207661]) (.s 3 (.w [9107650353454978, 56197001368305663]) (.w [9221122985820159, 46526560774048651,
  63221259142369295, 2504483131121757, 46496636509179258, 56244162484937112])))) (.s 5 (.s 3 (.w [63342177681407999,
  56135466838283463, 9085905159004994, 30169374032383886]) (.s 3 (.w [63249936601731315, 46550896300888671,
  56213720649338506, 63308780092803267, 9130000959668223, 29956473887429412]) (.w [56221333126325490,
  40251952746048251, 46557925199593896, 9129451203854335, 29834703860974372]))) (.s 3 (.w [63384921195937791,
  56200870705626024, 9116162190812328, 30942594405905174, 40110596917177540, 30322609396796634]) (.s 4 (.w
  [30062915646128127]) (.w [40336546161886921, 56174262529451937, 63234356822409215, 30194514559615365,
  9199674139540962]))))) (.w [56349838549038871, 2733869247895402, 46357956126460777, 30049518347495454,
  9243635616039870, 36940498316820479])) (.s 0 (.s 4 (.w [46295555562799103, 40464365457709275, 9265903015704245,
  30093577350958978]) (.w [56154967111171910, 29476889808265417, 9180990811406335, 2621923944408615,
  56193093621334507])) (.w [56074688323480168, 9212326892797951, 65975510683701607, 30028835562683768,
  56433059553775563, 36907212215963719]))) (.w [63237117633649556, 39892069019796902, 30309002884858802,
  9087120006184959, 46685884816044297, 29825628814615175, 63418405920809878])) (.s 4 (.w [29731918098612788,
  36908317035957210, 9220848107913215, 56145259292148543, 65694732164976081, 29252720174603060, 40234913072722691])
  (.w [40109703424453983, 56145960656103834, 9065473371013119, 29637136871462143, 65854219160203370,
  46348332701335627, 9025483949903779]))))) (.s 5 (.s 2 (.s 5 (.s 0 (.s 0 (.w [29211705287025375, 3976452678038200,
  47376522706172537, 3183983648461212, 36298039928815615, 47139711769668931]) (.w [29380216628902486,
  47226850144135525, 67415731783082382, 3283488527997758, 388843221040414, 3184736019074739, 36305599071256575])) (.w
  [67431811676088539, 29561356493736606, 3320800608218894, 36292426667979042, 29192860810781709, 317071665659903,
  454268287976799, 66988299211152912])) (.s 0 (.s 5 (.s 0 (.w [29391950355522134, 63863235500215640, 3091075393216099,
  3363820414666262, 423597940939780, 29772445684490957, 36304980595965951, 36453639799042679, 47052989652004170]) (.w
  [47120535304833644, 306855771990186, 29594671656830048, 365526364317491, 67206480678286383, 36364697821249535,
  3223703750141960, 29660023086164023, 47163073710603426])) (.s 2 (.w [29337176742141996, 2953362634072593,
  63877168625127362, 206928081882760, 36206098995656234, 36564327901167615, 3251326183425596, 29977023945454081,
  46978636197686757]) (.s 0 (.w [29692466950459070, 3145713625417888, 36436997688750272, 235401001485283,
  63760580841815981, 55782523450426093, 331070099999579, 29527396068441812, 36506947138093055]) (.w
  [47043293914039703, 3025996729217334, 29968359416500913, 55628699206334451, 36486812331409407, 29505816490531733,
  3336537515847998, 137955840444558])))) (.s 4 (.s 1 (.w [67299388993302069, 2875017858246321, 91740501442559,
  36489891599308779, 29808184579415709, 66747849509839151]) (.w [67098866741429613, 63594729337297735,
  36639057775343807, 114624087195647, 30502172458295138, 29398830527654486])) (.s 1 (.w [123763777601535,
  2826570618061367, 30595697978586421, 29675064853569035, 36618840821934310, 67081343482925906]) (.w
  [47180668976282009, 67135836898037474, 190284231081983]))))) (.s 5 (.s 0 (.s 0 (.w [67195141345766018,
  36297146575618047, 47310405381011141, 3707074826796469, 469814093163660, 55543143132146678, 29205997628155157,
  28983755233215118]) (.w [504853732482921, 66915590972853651, 67431330166236205, 36216195032023039, 3659107816991291,
  55527880915025430, 29368241380956519, 29017288818649527])) (.w [29310792461793836, 67454076462316701,
  423793013030911, 36324314642215622, 66850103202143106])) (.s 0 (.s 4 (.s 5 (.w [36371501049446399,
  29395445444274012, 46987080974915610, 66793888378398831, 55587673777396505, 3336538782571626, 204272745578171,
  55683615638796668, 29145119440643694]) (.s 0 (.w [29471039718669639, 2979061935945776, 151457726726143,
  55714915567648817, 47020897430335630, 36427267499523820, 63645994921505242, 29198100508928778]) (.w
  [29213699555336367, 66485269603571228, 3074168323731485, 55833694290826435, 36480009103212543, 55644028842679696,
  175091731442262]))) (.s 5 (.w [3432400993565222, 29182827732720788, 36296253222420479, 384399846168104,
  29304749143341430, 55515868548647879, 3269537778472757, 55571249082313475, 256668818595125]) (.w [63820199439878399,
  3026065871214496, 36395795708534810, 55668571913947327, 29284676255173807, 230416405495807]))) (.w
  [66620510404131550, 29609439689255485, 3298123446174353, 36398782681710591, 29405891813154545, 66896211802083406,
  160799003080793])))) (.s 5 (.s 2 (.s 5 (.s 0 (.s 2 (.w [36673316991270911, 63552147071320395, 2864369689535801,
  2835715404893930, 68741260545023, 29962526963011710, 55948997459294033, 46823323579053188]) (.s 1 (.s 0 (.w
  [46876315356633471, 29405687260287946, 436576882323010, 29897174891598364, 170836619165695, 55935425208865452,
  2945875022666579]) (.w [2897700604044665, 36602115998827626, 29901567854285863, 55914375507216633,
  29521411897440999, 86174223826943])) (.w [29711287262598034, 55897253354822832, 47138955305054503,
  136064563937279]))) (.w [29903147768209570, 2817365576389808, 9109256027471398, 36592159289245695,
  29699253571085563, 66677684033576099, 60852843766648])) (.s 2 (.s 0 (.s 1 (.s 0 (.w [15324443312127,
  63432524313881276, 56047495889213299, 30122637975173686, 29983136858324490, 2603581969329372, 46710005425154802,
  2755107171071266]) (.w [29935657407840778, 2696770929335706, 30446509010681828, 31028286896550372,
  55996152616929579, 36871567563107256, 46756667503195153, 14843406974975])) (.w [30561475980201522,
  55905769231470768, 63537406284947567, 29905824651401862, 63840393887743])) (.w [2688653254794292, 36658404864819199,
  46674002859700305, 30455098506186383, 6106365216265])) (.s 0 (.s 1 (.w [63415506757264104, 2784931627591012,
  56042820437822308, 9121760396149608, 29499142506151522, 46704646146361037, 29979428835049267, 40956808134655]) (.w
  [29942319695867683, 78683800862719])) (.w [36622099165494561, 25357486915583])))) (.s 0 (.s 1 (.w
  [29516253337324686, 2947450224006729, 31007933579919, 55865326934976555, 66291136898259961, 29677269057170062,
  110088601731071]) (.w [39803420753062345, 55742427292391620, 29604427867108911, 144379620622335])) (.w
  [36523837415701523, 66256159697058414, 91328184582143]))) (.s 3 (.s 1 (.s 2 (.s 1 (.s 0 (.s 0 (.w
  [30832505407385293, 30624561830110628, 9102925485834239, 2593495005712708, 56149159508940678]) (.w
  [56070654645249107, 9009741875380223, 46684462607464900, 30982315346622865])) (.w [9031251071598591,
  56089058930030484, 66021070633649881, 31059075011888631])) (.s 5 (.s 2 (.w [9061320053792071, 63406847793998462,
  2598148597598556, 46683921024822426, 9103887558508543, 30385421782014959, 56111464148582816]) (.w
  [56009756365124795, 10445360463871])) (.w [9064648737292287, 56084391932577694, 63341117777691355,
  30679125587889739]))) (.w [55994778378746314, 19516331393023])) (.w [30337658054364334, 39745765704928152,
  31124906503909478, 63397608635457803, 23021024706559])) (.s 0 (.s 2 (.s 5 (.s 1 (.s 1 (.w [46671738818975648,
  2636566298340112, 56139220445295029, 30735748478796771, 63379644239898621, 9077155682058239]) (.w
  [63336288415572375, 2616843089763453, 30657476775360346, 56182166160477339, 46719702084879212, 9061556360839167]))
  (.w [63391836840843513, 9033106497470463])) (.s 1 (.s 1 (.w [56052558474063785, 56212196211177116,
  63305509852557139, 40189623967713915, 30875180359877182, 2524073648682202, 9116600661704703]) (.w [9192800141772390,
  30770658661486816, 56141015730516953, 63336116395028058, 2558778562703525, 9100795182055423])) (.w
  [9073238671884287]))) (.w [56046512808089114, 9027059183517695])) (.w [36801095418349500, 9079423424790527])))))))))
theorem root11 : check ⟨true, true, false, true, false⟩ start tree11 = true := by decide +kernel

end Cover

namespace Cover

def tree12 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [2321694262359208, 65988295333132537, 22159557483715393,
  1417270488203263]) (.w [65775134357605656, 1234046810571023, 774486813300849, 30094801487672215, 1837696246874111]))
  (.s 5 (.s 4 (.w [66246197851423073, 36032690448686987, 38644813237403425, 2124946027708937, 36142954047899836,
  38744741869817871, 1794471696007167]) (.s 1 (.w [45090834416140287, 22075238651793093, 1023516466368391,
  58261197032152465, 28895235487501691, 2250853079446905]) (.w [2376529687815730, 1921144129376249, 38373850227548638,
  38636853178477398, 1415352266919062, 45045548280971263]))) (.s 1 (.w [66066149805769327, 36141359521857535,
  2130193456894195]) (.w [22041498596712618, 38785483383131242, 39004632740899510, 36151736162844671,
  66021001079140961, 2070563121317520])))) (.s 4 (.s 5 (.s 4 (.s 5 (.w [29660290778590850, 1385728248381439,
  66158039117691680]) (.w [46537965237890819, 2525514987775813, 63263166239442748, 29568768491804144,
  1099099310915583, 66014894627580567])) (.w [63288128523889462, 2402846932586213, 1719842344271871,
  66199274305482146])) (.s 2 (.s 3 (.w [37233673650936894, 65887702550428659, 2076084111671295]) (.w
  [46370682969489110, 63282735334031359, 2078299046581274, 37387185423455859, 65965276399160364])) (.w
  [1746093184385023, 46439575050397013, 65919315473894505, 27946485000576933, 63214635720630892, 65849204074750509])))
  (.s 5 (.s 3 (.w [55088831706776539, 28808235439882239, 2240637897468806, 38466667653389385, 45246490723976736,
  38607985034174791, 2439632313900824, 66356366590757964]) (.w [66979980762668209, 2560378956496765,
  28803806616207415, 58121354434959038, 28229067689951231, 66446662749076158])) (.w [37077943454217805,
  22387225673861016, 22212540454763948, 66134053204745902, 28247003473379327, 2275809885270699])))) (.s 3 (.s 4 (.s 5
  (.s 4 (.w [1235301313806335, 55755285372091428, 27598917251322986, 65761873890074860, 29412031709975993]) (.s 0 (.w
  [65865703760984153, 55597530906234641, 1576768393707519, 1993156038131158, 36410517703987160, 29686061745517331,
  29263527734047134]) (.w [29149645625833900, 36508184088674303, 1300622844025475, 65929817769069597]))) (.s 4 (.w
  [56051265183005113, 1793198735818776, 29535787777129346, 39969378408344011, 36616083414473277, 1245609235316735,
  65506115613960827]) (.s 0 (.w [36349923133751295, 1500951790981827, 65684972526655930, 65513096797244886,
  55831778275902015, 29692382868518032, 29330732880713236, 1921865122298165]) (.w [28954883876067953,
  29694582743174799, 66039898796772017, 36416924623568895, 1813132971720788, 65587665897275602])))) (.s 5 (.s 4 (.s 3
  (.w [2393225130458811, 1777111873458908, 38919002318398218, 29168396876469646, 36191868337258495]) (.s 0 (.w
  [36140741046566911, 65965339615549422, 1699504462608232, 38753941069012537, 2071715146716168, 66874496320555418,
  22031807874749636, 29086222973425672]) (.w [1896529250710273, 29126693024045785, 38693951006474742,
  2129142639535608, 28963130887204750, 65942938722364343, 36165823655575551]))) (.s 3 (.w [1463657912599463,
  38883477826618935, 38435079464782391, 36108992648314879]) (.w [38605366140179971, 2472258539603621,
  38667427117894385, 66194860951869576, 28844942917686924, 2311656583631584, 36056697126518783]))) (.s 4 (.s 5 (.s 3
  (.w [29050818160945592, 39203981833488107, 38745004766290299, 1892213663111984, 28063525480199699,
  36339890090147839]) (.w [29539206339178144, 28966028130415079, 36338721859043327, 39045929678564264,
  36556975757355120, 65745921184170948, 22096129705576737, 2184686537658594])) (.w [65155070459546451,
  39176634101803953, 36484407149723647, 35366378501195, 65616039828646463, 2027545050022725])) (.s 5 (.s 0 (.w
  [36248218308182015, 38902648990629018, 21934295063231400, 226921498946938, 28176029146680066, 558594545772854,
  36063231013717420, 2310442143479056]) (.w [38945801968511438, 22063556991828111, 2295441776185191,
  65297041817733100, 306239950128889, 36112978377965567, 2225969022702707])) (.s 2 (.s 0 (.w [353476956552537,
  28181953575473714, 36161082011680767, 2132743186895733]) (.w [65157558558836709, 28059580043904731,
  22020607656624929, 36217913018941439, 36117601597538828, 2172296544088187, 2110254420751712])) (.w
  [64768176145865651, 183282642018762, 65289078403335966, 36317006504394751, 28282013638037861, 28043814169213999,
  21814654315026024, 2206247441938159])))))) (.s 4 (.s 5 (.w [29782065224437875, 29041606782877695,
  65993274616688092]) (.w [28515215591079935, 29288661184928052, 1976243951556314, 65726845897003622])) (.s 5 (.s 2
  (.s 3 (.s 5 (.w [66273690234201066, 2698900005725770, 38494334547995827, 54936080164546758, 45073173510619135,
  28859286600410089]) (.s 0 (.w [38513424350185897, 428686990806270, 28979690534338559, 22485082328963024,
  38673953228888545, 45045947248785757, 2568977243359165, 66095435631145912]) (.w [2522772949659405,
  58484398966459580, 382381615118457, 65756227286711314, 36071403094540287, 29006727398884667, 66090208249886304])))
  (.w [28333658733543423, 66295197216163214])) (.s 0 (.w [36060957734076415, 65833679513157682, 2857569022328668,
  2492599122330137, 327632797845593, 28890613236398815]) (.w [2679648637927998, 251199199174771, 36102051981164543,
  65791895647590304, 28343980777186866, 28976819069891698, 66154247400319581]))) (.s 2 (.w [65740774292075095,
  38741986720160983, 2480234342423287, 65670541012167661, 28447458187018239, 303220377796248, 2408414122305358]) (.w
  [29114663651478327, 28736583431363870, 217978180206591, 2702394640434204, 79193532871688, 65670960367443744,
  2427329446254249])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [21947971667523872, 29578752105463281, 1542408655339519,
  66101682173357866, 38712789798787917, 1830275844218195, 1261260529229292]) (.s 0 (.w [46106385531619283,
  29630347554833300, 38958862532997398, 1729050754154495]) (.w [29600914604031999, 65622313674811283,
  29783785459241925, 1682519080436630, 21555595694913337, 1448373230309299, 21705120722799343]))) (.s 5 (.w
  [28968493252678165, 2231463508471408, 58232197475963996, 22059159009037296, 29625381603255633, 1439535598665727,
  38643257107338561]) (.w [27721588717947627, 28523328956804858, 39752087113474738, 38920834228516924,
  1987642145112063, 21954440003383555]))) (.s 4 (.s 5 (.s 4 (.w [66002109014843662, 29605041988462732,
  1105886324181497, 37359500030301854, 63287133380542463, 29345781800149629]) (.w [36889447280228274,
  2404437320620721, 66253903763372266, 63464131430814461, 29203509870067711])) (.s 3 (.s 5 (.s 0 (.w
  [65809281866991206, 46318937419934941, 29305096426998461, 29123530423133961, 46376713264824319, 2037974381881541])
  (.s 2 (.w [63233257310781439, 2214979073909494, 22097230011709089, 65991186406304915, 29983477750945118,
  46349874602314744, 29795122091620910]) (.w [21902206877095109, 29834633748938403, 46381661067149311,
  37361619508872795, 65880357761296447]))) (.s 4 (.w [28666742399762213, 65730943606223408, 21693090382202999,
  29861019755915459, 65491723839436876, 54067178625826815, 1732163319655480, 46232575184829835]) (.s 2 (.w
  [46358914920349695, 21910862437826656, 37258262488700003, 63309078392333968, 1969737030222259]) (.s 0 (.w
  [46306756837507071, 67218299796661564, 28858559308501990, 1919919401132539]) (.w [1839897595782069,
  28522799488876018, 65776707320898851, 37394533785166974, 46306756837507071, 21731644802714531]))))) (.s 2 (.s 5 (.w
  [22103482287210687, 65748736125930089, 66147584852610821, 63322386472108031, 2147352232963967, 37305475781568810,
  46509095244407134]) (.w [1971437554705307, 46352066776631860, 37238412957779788, 21699206248874767,
  66257260561439079, 63123099989573631])) (.s 4 (.w [647484685013958, 37038634546194923, 28500789992737399,
  65674389714119896, 63148444779113222, 46346682853490687]) (.s 0 (.w [2020153009200903, 66093639353744776,
  28476282107345226, 46449762068594687]) (.s 0 (.w [46349688295115235, 21740712207680847, 21849153761453557,
  37197757499391444, 46454434993012735, 1918583398989461, 66151371624413626, 28602617003394610]) (.w
  [37309671813338079, 28596888168943564, 9057991648143810, 66210742866162062, 37202677210774318, 21847710188771187,
  46349019315699711, 63167167184043541]))))))) (.s 5 (.s 4 (.s 3 (.w [22386607535168877, 38354277555303479,
  38748518635947810, 66374158833110413, 2566762139433522, 46705204097740835, 29101530166591487]) (.s 0 (.w
  [28731681942798335, 2492473649161213, 22445705752924380, 66423972907251649, 66482869452501791, 38600903131658037,
  46783514800271851, 304794383611932]) (.w [22465845625557010, 329097574088703, 66479893136795767]))) (.s 2 (.w
  [46770370530312061, 58491201472354771, 66517571629695162, 28312839277717898, 66897176326944827, 28575174251162675,
  2455326890073097, 38368214165487615]) (.w [2517906164765068, 66412708030641986, 66659198881050917,
  28763332489863662, 46795149207836463, 28424814989638946, 407231619137535, 38450105916046257]))) (.s 3 (.s 5 (.s 2
  (.w [38679451374907013, 2221921091191435, 46509685452308479, 197590037663297, 2487924721285036, 22260920440760518])
  (.s 4 (.w [46452167250280447, 38819032730821684, 91641953058963, 28552311358705677, 66092552158993688,
  39052663680942189, 2244693402245334, 22103071203507117]) (.w [2200826843087361, 9071245807058943, 29005548589709395,
  38556806089627284, 28258799323980357, 22260369933853317]))) (.s 0 (.w [28668537318098567, 46443459052786250,
  150014617714687, 39083655303832518, 2137958752675510]) (.w [46512373750509185, 9082034764906495, 65938194737129627,
  2095815704239597, 21997449231757555]))) (.s 0 (.s 4 (.s 2 (.w [28458286508084039, 46662586288046079,
  66550003792032689, 22261125122978239, 101740953105179, 2245712054428832]) (.s 0 (.w [46623879329116509,
  38600005711209207, 2191817580199969, 28363345547493375]) (.w [46514940428769945, 46607067965010057, 90984587198463,
  2245493971519027, 28673420194535294, 66390646071657854, 22147463137754468, 28525266995885727]))) (.w
  [66262687453646078, 173928995618815, 2664806363906819, 38573617991939084, 2253596885815576, 46852397497779289,
  28600708512238931])) (.s 5 (.s 4 (.s 2 (.w [2270714373811216, 63466045922804356, 66510493143400604,
  46537831217139221, 37091615831569135, 9015583030902783, 22229721165617042]) (.w [305458074091519, 46428074454424344,
  22144302364984832, 2325266669240399, 66215824369707575])) (.w [2422776729970690, 22421103913989270,
  242442313924607])) (.s 1 (.w [37029582531131769, 28379086312309421, 14637248544767, 2159592849807288,
  22026654282201020, 46527220334888497, 148395767154514, 66055499031132619]) (.w [66119406987087447,
  63267994992134164, 2151062657015384, 21783868289323105, 46445573113096608, 42193758715903])))))))) (.s 3 (.s 4 (.s 5
  (.w [987699940479521, 36438980320125661, 1442971572502527, 39112456136490560, 21763184148034157, 65867905405466268,
  29365817460508655]) (.s 3 (.s 4 (.w [65239670298401665, 1517875802144767, 39561460696191176, 29748061960663850]) (.w
  [21508168362501881, 1550348341336003, 1827752141435911, 39386503465089651, 36529349687508991, 39656704591926723,
  29607602506578601])) (.w [46131525597402451, 65460886800409666, 1817286562283519, 65583429351797484,
  29239759075900863, 39371326585148907, 29501090656967981]))) (.s 5 (.s 2 (.s 2 (.w [38933707355018080,
  621568465047472, 36220963699643795, 893147039137791, 29273832502340088, 28971723504702509, 38746195059624373]) (.w
  [38939346132272922, 28859247626088315, 36230626122137599, 836253965001209, 715884667927454, 38827754477855612,
  29030147050121170])) (.w [28165863382880804, 36244370592032269, 36208292292198399, 38813318550997821,
  2532381757241766, 29231564551799646])) (.s 4 (.s 2 (.s 3 (.w [36148368908484607, 29401149400784093,
  1820619492604515, 39155131003692673]) (.w [21891142111819585, 36287270657129012, 28716288780009471,
  65211909102964708, 29251836853910512, 1821827177939302, 39058175182346862])) (.s 4 (.w [39272154384381004,
  21670894249309456, 28771197386557269, 39243150928679296, 9086987912437234, 36532579502915583, 28840303731796654])
  (.s 0 (.w [28560943684672897, 28797737113696394, 39348635682120716, 36315082359046143, 38443020424870,
  39134440360542211]) (.w [28575006609688400, 28715082246073205, 21733153395074562, 36366621966598143, 72751738145464,
  39268028615971976, 48350748959622199, 39089221199269380])))) (.s 5 (.s 5 (.w [378644854276772, 2370343401292307,
  39020847272052714, 29489040282899554, 2510060158177833, 36253784585797631, 284140834111774, 38896742194171424]) (.w
  [321400992694271, 28109978678826456, 39152719497065309, 2290644887853367, 36341990087317431, 219664636113688,
  39066337088994283])) (.s 0 (.w [39305410680766385, 30300341921005136, 36330631612020773, 125619203473407,
  28223941698984901, 2102895917480555, 39095612628762509]) (.w [176196738351103, 36445180349845551, 28158088921792288,
  2036717604796187, 39309121930832690, 21751501837175666, 90252007954289])))))) (.s 4 (.s 5 (.w [65892918082229049,
  29187498231988223]) (.s 3 (.s 0 (.w [28503844284649346, 46189452690718719, 65573022246641062, 65832918983227222,
  1864381777116929, 29237705214346654]) (.w [46092125829048527, 28934885435506687, 29821917886524617,
  39225632312296883, 9164843902854897, 65690419652454559])) (.w [213739027773504, 65719398429706345,
  65528077546776310, 46255873182482223, 404757717975039, 28647815267747657, 29028698208503731]))) (.s 5 (.s 2 (.w
  [66035715254609649, 28576610279222616, 378781755768831, 38640917036286022, 28215007652086664, 28935410656650385])
  (.w [38675876777119810, 309924840079359, 29005290175239763])) (.s 4 (.w [28945153581314319, 38901895523122508,
  38733459012822453, 97091100097651, 65977027348524757, 9055654225474074, 21981025367893512, 28657877224783871]) (.w
  [38850765136120344, 2311661026817322, 28273328283461058, 22303868623669564, 28752795423480274,
  141630841552895])))))))
theorem root12 : check ⟨false, false, true, true, false⟩ start tree12 = true := by decide +kernel

def tree13 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 4 (.w [29636602436901345, 1407002606974127, 27520711231631307,
  30130468305805034, 39445255630719551, 1100000941642609, 18014467228958719, 66124226214777452]) (.s 2 (.w
  [1635963591088618, 66568151419371665, 39165363434412644, 46676826118239002, 29848185596091097, 1765884393684991,
  66340409862502087]) (.w [55341813909452310, 1725351371798021, 1528748854718300, 39177391252156073,
  46588483805127477, 1351024912629759, 66243593442020741]))) (.s 4 (.w [65842893901088313, 1643838603001855,
  30076523958525393, 1469438719149416, 39526826657188396, 29918344868370465, 46155532793709319]) (.w
  [66025056138097473, 1831511493967871, 39235454772280509, 66125190320791690, 29982800889685856, 39331942509208191,
  1996924509931774]))) (.s 5 (.s 1 (.w [45164024725402777, 36202932173012991, 2401275955570841, 1975906647996343,
  55374464126387261, 67304542958281777, 66512485383507884]) (.w [66846121141981090, 38964915616356033,
  2236304581277042, 46869573143126312, 67101614685040093, 55438132186710015])) (.s 5 (.s 1 (.w [31032960031185464,
  39038513247468765, 36266263086037422, 36094286680293375, 66102505729462497, 2213286810621238]) (.w
  [65920052137234979, 30995852983340866, 39016953283800587, 66552622802003177, 36058613244774827, 39192162182358124,
  55558691085987321, 2244309390721023])) (.w [45830343694408548, 31193076443778410, 39127787580342367,
  2125630854397951])))) (.s 4 (.s 5 (.w [29420815984577394, 18179600131555327, 29835672868831162, 66246292855793992])
  (.w [46681509296333401, 46070567995965439, 2133899549154706, 65994965864634415])) (.s 5 (.w [2601132318103683,
  55273549039927295, 66494082284362804]) (.s 0 (.w [204244909196964, 2651755854030140, 46037032891318271,
  66310174944532658, 2391169698642747]) (.w [45930930019237887, 31386522202425780, 2220949003231687,
  38809053240953861, 2498792375755925, 45757910624499921, 66266886841564365]))))) (.s 3 (.s 4 (.s 5 (.s 4 (.w
  [3777166318065408, 55709935675101070, 29530842790818443, 1202178526019583, 65919306685399074]) (.w
  [29332703386686425, 29453055969957034, 36182764293317987, 1318017443097636, 55613229413433343, 66305024136839950,
  66083334168319669])) (.s 1 (.w [55934218089267199, 55459588203626051, 1760972670223106, 65649063678234591]) (.w
  [39331938348849875, 2326163227636229, 29778289051139744, 55769291345100799, 46104633411905569, 9296721270493128,
  39727903126896822, 65702315758568752]))) (.s 5 (.w [65936273497488606, 2601858658090816, 66303714887953467,
  29760138811872405, 29211072894197913, 45138525732995071, 55425693038201806]) (.s 4 (.s 5 (.w [36228418586295467,
  39207768519906415, 2506557398848190, 38952604793209610, 9193188183537379, 65814859036541794, 55634738609651711]) (.s
  3 (.w [65318426193926329, 2028068081001566, 39247076838993317, 36081298699190271, 55763352070285085]) (.w
  [2493280215223249, 9165322770710527, 65881846392594687, 65386040107128447, 39379701177102795, 55707248244966828,
  36135331976410088, 2175203248932271]))) (.s 3 (.w [2162194262090363, 36113193353242482, 27745217241993446,
  38754486383791523, 45288471631233023, 39289058013304867, 55611519469251052]) (.s 5 (.w [39163506884755773,
  36030446286405631, 65597896720177227, 38963814157314158, 2526558390706538, 6022915838982]) (.w [45379662376861695,
  2403615346404908, 9101948746358969, 65300414808362967, 39180073251569605, 45134484867632600, 2308842709496987]))))))
  (.s 4 (.s 5 (.w [29361615515451047, 66098034856951807]) (.s 3 (.w [28990382039195427, 2292289732931029,
  46116472606425087, 39703988372582961, 29031132067961170, 65717619385156163, 65755835123233307]) (.s 0 (.w
  [28614659645595026, 28931473325353845, 46272878135476223, 56147748510547770, 56015115230796733, 65893398678310194])
  (.w [9162505272164351, 65894782906884392])))) (.s 5 (.s 0 (.w [29213705713356196, 45187247842000895,
  55301714408311456, 2814089200503974, 66319051912071851]) (.w [29425752408720120, 45062659430678527,
  66225374982234990, 55397199410195245, 2905879184964675, 66252521434395443])) (.s 5 (.s 3 (.w [55552624099032060,
  2621944905489922, 39140421343275665, 29577965746781937, 9083409154441215, 65843029248028172, 65977502248074537]) (.w
  [46457952804883927, 56063970345431463, 2760616796997691, 113387136614399, 66135360028000820])) (.s 3 (.w
  [39071215387368114, 39509164374656021, 9163055027978239, 65902944594399580, 45870474632922766, 2358952914479555])
  (.w [29051710426488094, 2508335375294078, 28443292340658238, 46456498699842183, 68719476735, 46199780368796954,
  56130344628805880, 66065396771973460]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.w [66816435612639712,
  46797213539500567, 29780215075808531, 55213480758635422, 1229803755667455, 29505313474930612]) (.w
  [39239590672958423, 46805334633235281, 46484206501955675, 27181500442709761, 55357048838140296, 66651716293758802,
  29674994199953407])) (.s 1 (.w [39173409353938563, 30446922580366568, 46305726045356031, 66110546376593102,
  2121795058694143, 30224892502377852]) (.w [21650419947316409, 2012678564964894, 46193644578799615,
  39097889097970849, 39432892802727736, 29930601667502701]))) (.s 5 (.s 5 (.s 1 (.w [2243556303546503,
  67065128143588366, 46800193745041868, 47332673186213174, 29448443668260819, 55294783358238719, 29119192844001734,
  38703786420501045]) (.w [29211840466168946, 67188478896694014, 47124744603366341, 1339035340308381,
  38651200970686463])) (.w [55381282378066783, 67122024584767980, 2227903344659020, 29603191583300399,
  66807225073188299, 30054057567968357, 46854107469709311, 38806421564339461])) (.w [55384745704726338,
  2402655066866157, 66441840282012638, 2722187124879438, 2088041300623359, 30959911661460517, 39023700405677089])))
  (.s 4 (.s 5 (.w [3935633306699343, 46727457474084863, 29034183509693065, 29733731059000012, 66313632672195100]) (.s
  5 (.w [38876535036547004, 21973259445220179, 66219806573802594, 30022166489139814, 46411004283715583]) (.s 3 (.s 2
  (.w [21756931310403565, 63078339670188095, 30297318639301836, 2038168587204871, 46315071894192127]) (.w
  [21573381389240998, 39285757766893983, 46254530035187711])) (.w [67288187547999734, 9244874557845232,
  46351974253199359])))) (.s 5 (.s 1 (.w [38649393827760766, 46908184007573476, 46551770158396647, 2566894168098521,
  29304328292277658, 55156451051569151, 38913228765565563, 66596467976732438]) (.w [29404308795231946,
  38603700095833372, 46785869029310463, 66596807840763739])) (.s 5 (.s 3 (.s 1 (.w [66602163108351958,
  30683041567746933, 38860744817254798, 2386030206799414, 52148458275561, 65884800995558715, 46453953956675583]) (.w
  [9014410695154344, 46494910764810239, 2315925666097903, 38674909515833743, 22138804782551037, 38745704468270448]))
  (.s 1 (.w [31146278349459750, 90984587198463, 66139749568924715, 38419001016746889, 2577467835343832,
  46536322343329044]) (.w [38629902987412134, 36627481100287, 2389036520477681, 22255558640417567,
  46590817296819033]))) (.s 3 (.s 1 (.w [38984843013936033, 46333109936593758, 46230134620946431, 9247943490656268,
  31099550242354124, 9115756456517747, 2250439616734601]) (.w [39001261114475502, 46389315231068432, 9153245911797016,
  22020813043349463, 9090212382638079, 38908761825234820, 2191756327390344])) (.w [31368860680482865,
  63150179192610676, 38345468018687, 9246159261479490, 2377560213565828, 2187828017229151, 46424648179603306]))))))
  (.s 3 (.s 4 (.s 5 (.w [29611884204263408, 55427681147656795, 1175996405383167, 66396633533590149, 39431514649524706,
  29472146196365328]) (.w [65848879495249840, 28818150264494873, 46095032129683455, 21580733587917740,
  39481624180683970, 29751857549142499])) (.s 5 (.w [38867810179565938, 38821906231573814, 66288664857534648,
  29396972203267236, 66174313532071699, 45050083766435839, 55343956792126167]) (.s 5 (.s 0 (.w [2542775170421091,
  55549977973231619, 29798219004968286, 9032144424796159, 65839516079520215, 39132392042782717]) (.w
  [2507920235892200, 29809481703934395, 55540395103364267, 55520414997646940, 65833193789109482, 9067260077408255,
  39091701421960755])) (.w [55661753879840734, 9112614932054015, 2623779407538519, 30564361767472366,
  45879342234916668, 39264459208946388])))) (.s 4 (.s 5 (.w [46028829587583325, 46586488979238704, 66288261940585611,
  29288034826452991]) (.s 5 (.w [65921433980403300, 55975450514535368, 39637190512255273, 9039421963860976,
  29222296055378344, 29411114653041561, 46325311096225791]) (.s 0 (.w [28972630370114122, 29341021757580021,
  9025145232694495, 55824616224508121, 39457006038420774, 9289659020538621, 46222438039551999]) (.w
  [39039330252966709, 61529954575216, 29647442289137566, 66027048317086174, 9255757602095103, 46190616906599462]))))
  (.s 5 (.s 2 (.s 3 (.s 0 (.w [38849124373344487, 205952271777791, 2864297819138008, 66348661412994512,
  55222102482741708, 55332834307175572, 28885376604417646]) (.w [38980575372923204, 38548884545561750,
  29259119809328069, 45116404852830510, 55290296237329806, 211037513056255, 66395251668109975])) (.w
  [2871864369048090, 28700888385285693, 38745214387824575, 55230465004474881, 66305780057023138, 38855576090256856,
  235913963634687, 66500389626621153])) (.s 0 (.w [109195248533503, 66398341182772083, 55412441420523780,
  3042625318334456, 55367796840183179, 29187784262605857, 29102707475377352]) (.s 2 (.w [38688653808035478,
  29288044553676026, 66310380857060048, 24601572671487, 45126453046035082, 55315208985358337, 55262627431838970]) (.w
  [9047400148631551, 2955350270886364, 66341441297983049, 55385575114744221, 45063787270686364, 29347003254522949,
  29309820607950904])))) (.s 4 (.s 2 (.s 2 (.w [28331955825353622, 55486728196658335, 66310105259490721,
  2476032016010362, 39088947343380301, 39240544765764051, 46353322109294790, 6184752906239]) (.w [66262482838432864,
  39260951547791913, 55627617207938433, 46282844328690355, 39329259719062598, 28634675634230286, 66155417518636295,
  9023210892820479])) (.s 4 (.w [28995919266076854, 55697548739993197, 39440376914384774, 9148623937863679,
  55731038677073934, 66068145094451066, 28901495223432929]) (.w [29193959924561121, 55632496581836735,
  28711961649688884, 39201370247303683, 66040723594278845, 9042933382643711]))) (.s 3 (.w [2144872608528840,
  46448183835888494, 38977692706946596, 2565098692557476, 37933151158271]) (.w [28960725292981062, 28379642761061986,
  2675115822273211, 46350399926802383, 38795032101148217, 2366772378916403, 66328178228189055, 89747636617215]))))))))
theorem root13 : check ⟨true, false, true, true, false⟩ start tree13 = true := by decide +kernel

def tree14 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 3 (.w [65961353084879460, 36417405659906047, 29881228835066687,
  2198543591648030, 1539583621146294]) (.w [65821105174191213, 1810345895133183, 36456668995574379, 18154666083566374,
  10113480384537672, 66622090716215763, 29518067453854952])) (.w [29864126963884996, 10486276379921316,
  1224585737423394, 2028324075339775])) (.s 5 (.s 4 (.w [66695207712714579, 58357954670619398, 36384136853764968,
  1763013575678458, 29195482762777569, 36179223953539071, 1971055288055508]) (.w [1983819734883799, 58233366603806895,
  36123904774766591, 64209792854672068, 36091000761444782, 2110596586157912])) (.w [36407578774732799,
  2220592734133682]))) (.s 4 (.s 5 (.s 5 (.w [57561015532188249, 29592269433769588, 18079068676581147,
  1216128579796991, 3189479828984872, 66469062722305468, 2863683036201686, 29270012677181972]) (.s 5 (.w
  [63538715384872959, 66389889637276600, 2793665982311656, 66108224551072062, 46666792015921182, 1063897094669242,
  2209402181489022, 29375649328564007]) (.w [29497307851869622, 1115872157134887, 63383752964833279,
  66105880212272984, 2694904692731429, 63273609400352660, 2456799611083876]))) (.s 3 (.w [37247674377830399,
  29614677951726256, 65985004171482238, 2215297801308768]) (.w [46496223367593189, 65909612483339657,
  29603048664707205, 37014406890529896, 63266861134905343, 37197537962219933, 2643370849106442, 2297234716621514])))
  (.s 5 (.s 4 (.w [58202514198661989, 28999460983612872, 29127708801433210, 36783130715095039, 66465494655107676,
  2524537474344160]) (.w [58462752608738065, 66782556115232523, 29068819695665151, 57826413341893462,
  2649193867026115])) (.w [36784434382888509, 66354361527719840, 2382160661053439])))) (.s 3 (.s 4 (.s 5 (.w
  [36379884825608191, 2383261477838592, 29445434101860279]) (.s 0 (.w [55806365993546632, 65790584171131614,
  1927169005584383, 36491536321423061, 65252400170995357, 29662174413389256]) (.w [65401916637597148,
  29108819475475523, 2138624169702287, 29977911550113007, 36671805162782719]))) (.s 5 (.w [29045601096922483,
  2371516280403791, 36237498069811199]) (.s 4 (.w [65205786087002614, 36460355332866047, 1906421209567285,
  29189219807775539, 2246455139612221]) (.w [28552397266998000, 171810013309737, 28248453914526015, 64840341249304766,
  36285945300910079, 2371659513170148])))) (.s 4 (.s 5 (.w [65565600813889215, 57216181232045005, 66275470998144515,
  36686923447664639, 3067092317501271, 29269999083758382]) (.s 2 (.w [65524578695658391, 29287364186144351,
  36985097257222143, 56505074872683476, 2587160430345075, 2383952332543213]) (.s 0 (.w [2414743506973131,
  29152451298852863, 36900963211803840, 56426710828755909, 2593000880220699, 28949449415859260, 65646446360821169])
  (.w [29311132061359397, 36685029059345469, 2153808311592252, 28615202429730815, 65654622141203986])))) (.s 5 (.w
  [58087130580550622, 28934149032822494, 36333430459334655, 233787347878868, 36528133250717459, 57740097634451234,
  2757305564529809]) (.s 0 (.w [29320141074703540, 66062854648478068, 28555141607063551, 2489881225519130]) (.w
  [65489597449909318, 36427769536613544, 29020998179917721, 28381143891967, 2336270167860413, 36661457455116853,
  2479263439261673])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [22013736178204198, 1420706462040063, 29569064106560125]) (.w
  [1981113794822143, 30848035866193667, 29859538516508969])) (.s 5 (.s 5 (.s 3 (.s 1 (.w [58411624296775882,
  1335595843760823, 29785703345840558, 2094298281694327, 38661030898150945, 64069435903705087, 38439068351480293,
  29423830919464359]) (.w [66830103715073271, 64035669117509880, 1700629026953049, 38374124040486911,
  29526207767978774])) (.w [22339327672447353, 1727611878827509, 2482561089357701, 38292622741078015,
  29333251870419728])) (.s 4 (.s 0 (.w [1941005219846754, 1694375973686048, 38720279772179422, 36311234068348927,
  22516348922046023, 29559364622295212]) (.w [58218109927368145, 36296184502943743, 1232032787401142,
  38559265098212798, 22184091694632190, 29618253587169372])) (.s 1 (.w [29903629006619151, 1656082453272623,
  29500105524584233, 64060845969113087, 36518286451467769, 2341076481601629, 38562906470801710, 58523774642535267])
  (.w [38391215504132509, 64055797569646403, 1446384630638914, 29825902170865663])))) (.w [36594115932518105,
  22068507571359896, 29372234442353710, 21549054555441798, 30222160464479887, 2178751009914879]))) (.s 4 (.s 5 (.s 4
  (.w [978720620869106, 66162290384102988, 1170752361325571, 37192818014005102, 63393098813669375, 29462888441367949])
  (.w [66287441955566600, 2383421449374913, 63456703435368733, 29342872968888319])) (.s 5 (.s 1 (.s 3 (.w
  [22222573467688079, 66117830114394818, 63275176191590399, 37031093072665800, 2147363613861353, 37283967508044929,
  29607525884490381]) (.w [66224342102148285, 63279024482287615, 29329413664080331, 46491681934862246,
  22083141364877629, 2293106338366829, 65948160676118492, 37040098990468250])) (.w [29953515727242861,
  22011398568022807, 63353859992453119, 36986128303529125, 29799585764563965])) (.s 2 (.s 1 (.w [21897187287671101,
  63171478501195775, 37215547899178550, 46283880312076620, 29950835926067298, 2032462589887214]) (.w
  [2114434900821963, 9229040833847476, 21889834636031871, 63248279104380111, 37215520151835013, 30368101222253782,
  63144196868931583])) (.w [37081781536405996, 2212372735491135, 63193949770088447, 9344384885323918,
  29623192421613049])))) (.s 5 (.s 4 (.s 3 (.w [38638703903965550, 58531884451451960, 66501009592664717,
  38222129052062170, 2500031710479957, 29285629644767231]) (.s 2 (.s 0 (.w [66818425427289084, 2478679319132512,
  58447702984776493, 46807446945005567, 29110320627660834]) (.w [2543517201477275, 63547613271653756,
  58351497750152646, 29122490832434227, 29351756411364939, 46841463085989887, 66588495805651976])) (.s 5 (.w
  [66864259473100524, 58114894874605025, 29103316872986623]) (.s 5 (.w [66867011084298231, 36610249323774418,
  58240444327823707, 2716563735082178, 63733397662466047, 29201775581734559]) (.s 2 (.w [27021484209648,
  58382624839602218, 66690741289353653, 63585513348530175, 2665357780960460, 46832119828556081, 29637479621991806])
  (.w [21884222962917, 36730423157516236, 58394513257770209, 63609084129050623, 66713280438402692, 2661850441902815,
  29273201127862696])))))) (.s 5 (.w [38279052146795353, 58123349517148404, 29338653703320321, 66868388714132525,
  2952353449233565, 38190103433803360, 29120909059031039]) (.s 0 (.w [58296176943952095, 46904410126680063,
  2806174854479560, 2717048119875554, 29346541200496322, 38406567937781768, 66682219152166928]) (.s 3 (.w
  [56624848830463, 9683828527710704, 29256522389835040, 58374175254188719]) (.s 1 (.w [29097560513667991,
  113180978184191, 58235773640354812]) (.w [102804337197055, 29364111332627979, 66739256761425074, 38437002693762930,
  66844260079804558, 46928193354036820, 29279723457802039, 58278377519086397])))))) (.s 3 (.s 5 (.s 2 (.s 5 (.w
  [22260993409264200, 38433165837327719, 46632830754619391, 29664659323732642, 2356103016682992]) (.w
  [9152145548941115, 22317475988502874, 63327265554956287, 29781098614205517, 2291466094077250])) (.w
  [63333606668296646, 29864899699496281, 29490826908765800, 46681780099369914, 58540610720819241, 2406487355817983]))
  (.w [22122930257789479, 9240295719829503, 46505161384651012, 2250579744884449])) (.s 4 (.s 2 (.s 5 (.s 4 (.w
  [22197971856675809, 22392173024053638, 46663483754267421, 9157914034425826, 66452902687148312, 63383203209019391,
  29615208932537075, 2472186558926661]) (.w [9026708486905028, 66586425148076795, 22379048074737675,
  46720467187652532, 63477486331101183, 2583509680406875, 2393167634147089])) (.w [37361683130317935,
  63298403374727167, 53652925109156, 2211135558603367])) (.s 5 (.s 1 (.w [58525079992381550, 36820033074102271,
  63545403923694111, 29439974141688177, 2435640738386918]) (.w [63410433161063891, 63518088581458661,
  9140102722748415, 29725850845729205, 46802577372252849, 22416980878933008, 2481190393384727])) (.w
  [63304838955205768, 9146218756177919, 2294904059852571]))) (.w [63278684255175691, 63556589601761819,
  58539923280348685, 87273735454719, 66725238569559138, 46803050507011500, 2468760495551608])))))) (.s 3 (.s 4 (.s 5
  (.w [29462376138932223]) (.s 0 (.w [1865527634952191, 36606096364483816, 29656555807666561]) (.w [65225713586007323,
  29183801440835969, 39526894019048865, 36739081530507263, 9220307273008216, 29705169562685607]))) (.s 5 (.w
  [36407578774732799, 2528946815099639, 30133834723716781, 29368805311217990]) (.s 0 (.s 5 (.s 0 (.s 0 (.w
  [28222127022800895, 28163182936247291, 55669269955585006, 29820421665784563, 2348301031304316, 36322883474306539,
  29708813621263651]) (.w [55766337408388635, 30015912616025414, 2244799334814784, 36304765916483152,
  28102699231127502, 28331665868718079, 29825715833541675])) (.w [29897790078773954, 2208104641039160,
  28296927751879664, 36423109376475135, 171441655609370, 29656105382248769])) (.s 4 (.w [39362313569954069,
  2067928805814088, 36501483723255097, 29869402681978125, 12163347382271, 1995210353477144, 29622839905200643]) (.w
  [149945898237951, 30223789437102514, 36376951706108307, 39263012641200319, 2138915886367525, 28279942974294756,
  30299243576065907]))) (.s 4 (.s 1 (.w [29799587300041293, 28786800539974717, 29856619906830018, 36513304807100953,
  36528216133977696, 1969854409383806, 9042864663166975]) (.w [9029670523633663, 29770526295760365])) (.w
  [36430372241079544, 2275375085112202, 61435212201983, 9109111495397459, 30187298360480565, 2143569403309608,
  64738695006140501, 29978805400742837]))))) (.s 4 (.s 5 (.w [29304183903485951]) (.w [36917408572637183,
  28503143582608452, 9154343608687222, 29431754939269313])) (.s 5 (.s 5 (.w [57929764589948870, 97925254348799,
  29072023495488652]) (.w [36551496608202789, 2756698346759443, 268088818265551, 97856534872063, 29177718610649373]))
  (.w [29020860752579676, 36677040393540543, 2371516095372874, 36513764312060761, 29457983307686649, 2679168098225508,
  9032969058516991]))))))
theorem root14 : check ⟨false, true, true, true, false⟩ start tree14 = true := by decide +kernel

def tree15 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.w [1844669456996788, 1953724070835634, 66777671920963062,
  29786190799114976, 36255376615411825, 18197604634460159, 66902465981548408, 29727380733731093]) (.s 0 (.w
  [1545471776630893, 66393947684047714, 29962725195472041, 66563817439453385, 36413213771825151, 1724255977124783,
  29710411531732721]) (.w [66535160680815410, 29792036572352450, 66324404014848922, 29692452793781536,
  1454615055079877, 36351847279099903, 10148093434958834]))) (.w [1617266680416230, 30018688222037094,
  27253253701674320, 66434215472763168, 2148651879104511])) (.s 5 (.s 4 (.s 2 (.w [1832859183352242,
  66961853474735103, 30073785645952938, 2068453338557670, 29706574756595893, 2306706675597311]) (.s 2 (.s 0 (.s 4 (.w
  [29568575742752531, 47281555651651935, 67319387815910643, 36168975046186545, 1956374783197183, 29803370897652530,
  2391795136179773]) (.w [36243957700624383, 29489442779117176, 67258092875525733, 2224307662390367,
  47322994151730731, 2492554880851688])) (.w [36513819085766655, 30351882284089344, 9985570844348645,
  29585191153619150, 66920748227327280, 36086116108877654, 2414820168088639])) (.s 4 (.s 0 (.s 0 (.w
  [36181697854701567, 67234655769025719, 47300867326823248, 29511135576130067, 55473701917931017, 2020729219572678,
  18256298369788668, 2119267612439552]) (.w [36269727504400383, 9931963662829036, 29420757093383610,
  30062987855502115, 2056873195080329, 67402812512799364, 2480226817447966])) (.w [2609626623026252, 9794080913440144,
  29728531737005805, 36280310303817727])) (.s 0 (.s 1 (.w [36183278402666495, 2524300090903662]) (.w
  [67306194156834326, 29439796735321805, 36167947778370840, 29678777180294191, 55465001502113791, 2312240491537882]))
  (.w [67408309251806317, 9786044435890285, 29924586720779446, 2520363084123564, 36224029052370943]))))) (.w
  [36082947966631935, 67210878489701854, 55368660313236230, 29760345669265016, 29537286337980104, 31515509354063920,
  2588000923866147])) (.w [30976749656460804, 30009401406245891, 36523714690416639, 66680231315735794,
  2313985148226696]))) (.s 4 (.s 5 (.w [3280673884640555, 18200284694052863, 29389633802672192, 2506625982131407,
  29760566770643071, 66287656798087991]) (.s 5 (.w [30329753934838150, 66179886026596711, 36877138959269887,
  46444041581812470, 30003139518462334, 2482858680804398]) (.s 0 (.w [30765435542625969, 9283048296598695,
  30285440833549713, 46288271298265087, 37036285992274681, 2299618770895531]) (.s 2 (.w [46419594218307583,
  30967265910184923, 30152116570990725, 2160366262433110, 65971957643117982]) (.w [66843297647512250,
  36976850920013823, 9347322251798354, 22018888597680901, 46504268231869686, 30419712215038690, 65964307953178759,
  37150511571415185, 2322046796890039]))))) (.s 5 (.w [9980129606369279, 66717131710213716, 2718015330800763]) (.w
  [31301103247297443, 9335884511969279, 66459984029360362, 2477846169849127])))) (.s 3 (.s 4 (.s 5 (.w
  [36572450886070479, 36114009170116607, 29551538788603255]) (.s 3 (.s 1 (.w [36499113117745151, 2129021453936000,
  65397394781670094, 55930282124692941, 30593843941040882, 29894017760729357]) (.w [30096807686242090,
  2107029868407452, 65563616477839103, 55896175993026278, 36442419549437951, 39564966566814637])) (.s 5 (.w
  [65633923855523889, 36372531841597439, 55759752377269327, 2344388392773795, 29732896869992675]) (.w
  [65490723970224288, 39660144353284264, 9433260010504191, 2145544891890014, 30090614775016639, 29848728333724763]))))
  (.s 5 (.w [29831815244854359, 29465958998503115, 55367146648120970, 3119796866276225, 9287443751332854,
  2841001714509235, 36155653173018623]) (.s 5 (.s 3 (.w [36524814202044415, 2414668831530827, 29718219035998882,
  36199043782290686, 30506846897235999, 55738828433214518]) (.s 5 (.w [65601265179474473, 30020877054323702,
  2614524354592929, 36157371159937023, 65769506527579252, 55563511085552534, 39037478800765020, 2541934850427712]) (.s
  3 (.w [30281450747662925, 39126607862865230, 39338675431909062, 30076054443951883, 55684867446392752,
  36178880356155391, 65511834149166146, 2431547701687119]) (.w [9019293882646527, 30065480326471766,
  39155894761661468, 65403429820640073, 65598141925754628, 65804673838110224, 2477402167953880])))) (.s 3 (.s 1 (.w
  [65127809189734446, 55843188278942307, 30987880576795990, 39917220312391049, 36445992962228223, 2263919414134324])
  (.w [36264642263121919, 30505336579767495, 2304266040009230, 30329351082901061, 65256822544439760, 2117537880925209,
  39579059575734433, 55832331789984853])) (.s 4 (.s 1 (.w [65043026448520802, 65599228641761354, 2284304126181375])
  (.w [39377848138726625, 36411299064415971, 65521626852969631, 30196440252663586, 9344474446561279, 2254364494635870,
  2284941557745948])) (.w [39185084479649248, 9208475288317101, 39494939501601650, 30678505697380325,
  45050908400156671, 2426022963986691])))))) (.s 4 (.s 5 (.w [66306264457272072, 2839150166679479, 36816756501326077,
  29373384416559103]) (.s 0 (.s 5 (.s 3 (.w [2567191709915131, 28751152864371667, 65966734421117774,
  29580367480487935]) (.w [29951384913218532, 9191477997592522, 56246701199200983, 46406125200867327,
  36912121515123268, 46236663898626372, 65935110670410697, 2842662863320846])) (.s 2 (.s 4 (.w [29576258996494092,
  30149164429807290, 46140730581712895, 56347627167390841, 9513958314250790, 2539135231512520]) (.s 1 (.w
  [65915526585697317, 56400528979517740, 2381748344193023]) (.w [2469313034288228, 9265869606765260,
  46329947434791968, 29953590392867990, 9287574719823871, 56254142228370866]))) (.s 4 (.w [40434818790633506,
  2952464540045772, 29720317768266637, 56371953801957672, 2231811982583718, 65619472420962303]) (.w
  [29282905645704446, 55974700666629212, 39721850649005589, 56157536413182904, 2118492062832250, 9191367452393471,
  65736438803753732])))) (.s 4 (.w [29931051742652050, 37025710467973119, 56361516355689886, 65827696121353220,
  46177355749628743, 65708610993292726]) (.s 3 (.w [30104080276109902, 2233806075298625, 2495484597553406,
  46397415340836595, 29572056845968665, 9337877376794623, 65781112310039844]) (.s 5 (.w [46446346366993060,
  2563529187992405, 29910090747178688, 9163467344838655, 65971606509735983]) (.s 1 (.w [56253379881502750,
  2376525663961087, 65793045573293227]) (.w [56432093132236535, 46283992028453168, 2378799385391544,
  36821036166942578, 56247786551381158, 9285169538138111, 65879921961906915]))))))) (.s 5 (.s 4 (.w
  [29578312990901516, 36030446286405631, 29212803411415309, 66251494616106010, 9452596067719762, 2903551309047963])
  (.w [2799358086616681, 55434424865970535, 36084803392503807, 29297110408797330, 66364669508177645,
  2869114509263828])) (.s 5 (.s 0 (.w [65978396707545175, 29571645838030450, 55867024307802662, 66266398315862449,
  9077430559965183, 2662067327339008]) (.w [9132681019260927, 65441421690749794, 66056877166841917, 29735472071794989,
  2655674387371066])) (.w [65604836777597939, 55830731017856938, 56031527343905851, 66038936661011946,
  9187450442219519, 2511637575843935])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [66961846282054769, 1652118186581193,
  29907287602213390, 1952320334069759, 29683023169751166]) (.w [2096012759924735, 30000352058176178])) (.s 5 (.s 5 (.s
  1 (.s 0 (.w [55435327026243258, 55175486346625023, 47045151906777600, 67553994411339048, 2758470319969341,
  67145390524005552, 29582041477491578]) (.w [38368086581873139, 66729572054696910, 31016814282945697,
  2766446013227139, 29669868313207155, 9914571225563135])) (.w [38311744869507400, 31496131179796743,
  38807617866081544, 54954707420323695, 47430540071830000, 29529377628749823])) (.s 0 (.w [55350927247179532,
  66933391329332420, 2500367336947603, 38746389699202915, 55287292935274495, 46924284562695727, 29814319795659021])
  (.w [66718583707312066, 2394120744511729, 38486697113515494, 29900462803124223]))) (.w [9499048542809241,
  66527743124474838, 2111680800620543, 38639393293768621, 29638108331301131, 30314519755067139]))) (.s 4 (.s 5 (.w
  [66459991116121343, 46721204001701887, 29505462819588632]) (.s 5 (.s 3 (.s 1 (.w [66314924613468440,
  2374000910898735, 46524872456667135, 29810204706010222]) (.w [9180989088346567, 46479723760451583,
  21982674437087525, 63281595196771386, 29738233607984733])) (.s 0 (.w [29561066049565632, 46551192016257023]) (.w
  [63828987100818085, 36931922468626167, 66427889566428667, 9240295719829503, 29905211411430050, 46524516871469633])))
  (.s 1 (.s 0 (.w [9244137700526896, 63194527499818660, 30297528488091437, 2466288146858815, 46380011799707647]) (.w
  [56698997173643980, 66252311906623289, 36826906091240992, 30393046849435509, 2475964013308276, 9436695984340991,
  46347753598457071])) (.s 3 (.s 3 (.w [9361860474175487, 46265771435797495, 21804967697458023, 2125489644926434,
  30254664793391003, 37369796962191128, 29891325279327030]) (.w [9298707275055103, 30148888264583043,
  21882343402398596, 46394741884689419, 2175046590875825, 63089636283170372, 63175737384194389])) (.w
  [29708050134200498, 46496568189714495, 65946440792826952, 9288858661917649, 63171959537532927]))))) (.s 5 (.s 0 (.s
  5 (.w [66921848924383612, 38536941006633458, 3031435549816820, 29239862473261055]) (.w [29693411507624353,
  38359083161578395, 38447109531746096, 29503285255648267, 46909907684818943, 2693967905702788])) (.s 2 (.s 4 (.s 0
  (.w [66980264303100917, 29780121051215927, 38461263869525271, 46829712055468031, 22499170381049713]) (.w
  [29819717417959423, 22488796937033538, 66800922285203716, 46824799343911153, 66634665584446156])) (.s 3 (.w
  [66983831937712631, 2649373051671826, 38441400408211455]) (.w [2666246977880063, 38367425777577905,
  66886674052989819]))) (.s 5 (.w [29525117021192191, 38313662038453256, 66850523605777043]) (.s 4 (.s 3 (.w
  [2469801758918160, 66599830066907966, 17660905521151, 29541443583960618]) (.w [46907922061559552, 58478556965806051,
  9008230046892031, 165358912467409, 29503348896663400, 2663433987982470, 66637074881777223])) (.s 3 (.w
  [38433263626004673, 29388413931858813, 66727164949055980, 2738952184266751]) (.w [38474046574185915,
  66858967206137631, 21028159881215, 2641926115632856, 29223582412563939, 2854745826793082])))))) (.s 3 (.s 5 (.s 2
  (.s 5 (.s 2 (.w [9021658499451527, 46618949420318719, 29983827425561908, 38391786518849609, 22295004519198035,
  66458471493938971, 22483226893902412, 2455579547829549]) (.w [46639221665955839, 29972575004330598,
  22337818533408918, 66370032545817909, 2485697464316753])) (.s 4 (.w [46547068847652863, 9156097957853713,
  22138461800975180, 63299653720233443, 29680018274271527, 2350176277729068]) (.w [66890920855228164,
  2462356290404351]))) (.w [29996700769794574, 22445705698174292, 29677829154789646, 2380854990995455,
  46650397713162890, 2515283557349714])) (.w [21980268683033065, 29969183747600927, 9192879280881663,
  2232150291735301, 46403673392925968, 2346714752767249])) (.s 4 (.s 0 (.w [9280359174766591, 2099381805474429,
  63279653085829390, 53151317993646, 29386580131940347, 46683040052551112, 2479958807349283]) (.s 4 (.s 0 (.w
  [29488628316394725, 2738609385942656, 66475580064855847, 9229712920412159, 46602763231349510]) (.w
  [46689747317372799, 29681248406983344, 66546224408085996, 63400731466995959, 22336991073786742, 46666092088815760,
  9273487227092991])) (.w [22419523194815771, 2691879877176484, 66497433618641906, 2414873918145508,
  46763136080957075, 29564424931739832, 9134605164609535]))) (.w [66543749619445357, 31421362451602101,
  46784504085005973, 38604131280632145, 4604204941311, 2580355967165411])))))) (.s 3 (.s 4 (.s 5 (.w
  [29558583406362623]) (.w [39661104734856624, 9350178163130367, 2453012726235505, 29814512090666866])) (.s 5 (.w
  [36286511866113495, 11616061106207, 55752799268545283, 2729403584252034, 30241106505814371, 45070699609456639,
  29517368238065594]) (.s 0 (.w [2436741055608294, 55699972165992628, 9136460590481407, 9198852693516427,
  55656068430114741, 39389594990414634, 29963700966465671]) (.w [9140996075945983, 29880266391169297,
  39187697486868310, 36122261478950477, 9258113350968820, 30051650854197449])))) (.s 4 (.s 5 (.w [66379792137388889,
  29398535745044479]) (.s 0 (.s 4 (.w [40284250894853628, 46300984401461247, 9177080402727720, 29677552968741189]) (.s
  4 (.s 1 (.s 0 (.w [2365337892699870, 56261120367917438, 40145644029323817, 46368329488662527, 46414673744104058,
  9284455595691281, 29338014126737385]) (.w [9317124094820351, 29069717694029163, 46491904801966878, 2413568054632437,
  46333736171863405, 29616933066274638])) (.w [29523467753750527])) (.s 3 (.w [28731081641783948, 9248885654421503,
  2408421982963073, 46223360566268881, 29536060715549162]) (.s 1 (.w [29090611523747997, 2670374884716420,
  29144755249413046, 46494176091419377, 56142164293455442, 56170549380940339, 46471246564802409, 9214251038146559])
  (.w [9238509013434367, 63215507718260128, 29379891915640390]))))) (.s 4 (.w [37077163025073455, 46255423388385279,
  65800968488644486, 9074506756932950, 29731908012640729]) (.w [66244752165769961, 46344554018680268,
  9310389586100223, 46478574910431371, 9436973557343760, 29827075244147347])))) (.s 5 (.s 5 (.w [45088202818877629,
  3098984534218754, 66899238310653362, 9046025759096831, 29330153968273746]) (.s 1 (.w [29524858069209390,
  36063861677698175, 2916663946864128, 66371196153847795, 9071108368105471, 66301102381397576, 2968066862640705]) (.w
  [65489661329407, 2910888629525944, 29294444144890431]))) (.s 0 (.s 0 (.w [29093697927058421, 29023967681656263,
  2635740312282790, 46477255495587044, 2691334677623148, 9181471847743487]) (.w [29230392012370646, 2689962553265454,
  9225795910238207, 46502678775917578, 66285502195850778, 9128095548458711])) (.w [2710848606247368, 9551536542490600,
  29669020535361422, 2504826399660090, 66346594393809632, 9147043389898751])))))))
theorem root15 : check ⟨true, true, true, true, false⟩ start tree15 = true := by decide +kernel

def tree16 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [31388583417582408, 1202522123403263]) (.s 0 (.w
  [27848838741527182, 30860406146550543, 1396792084135935]) (.s 0 (.w [27780634363870490, 37029835494961330,
  30947269358121373, 1195787614683135, 65655493335642357, 1277039598528830]) (.w [31171498753325713,
  65374974804750719, 30969533405276361, 65625802560853039, 932194260257677, 37075477503887830, 1139712521666559]))))
  (.s 5 (.w [1844638063307696, 27848431955375240, 30560513522400490, 67451946363365883, 45419383713910539,
  1199429746950143]) (.w [28075617098399743, 65023973045482857, 45452168903116578, 1747896262642235, 1336485103214884,
  27782671993786326, 31132811410824080]))) (.s 4 (.s 5 (.s 0 (.s 1 (.s 5 (.w [3342242743285701, 67040935347017090,
  1067557071093759]) (.s 0 (.s 0 (.w [57119015726037627, 3678213276357146, 28240372809045046, 57004800649323375,
  45818038069921178, 45682120081104452, 67338765252055859, 1407512322506751]) (.w [28121269961575303,
  57068099352626735, 3657115323961242, 45693976972311275, 1452938465683727, 67350928470713108, 3935702016792712,
  1325873584144383])) (.w [67501905148149972, 56996150090542059, 3268436923224377, 45684983011999743,
  57510024673917670, 1182451333322335]))) (.w [37643369456733035, 57213366925953964, 28222563549492837,
  1109819549286399])) (.w [1015124110344191, 66894977204812775, 67050281566961203, 45726620074556977,
  37667255624590254, 1090335454818034])) (.s 5 (.s 2 (.s 5 (.s 1 (.s 0 (.w [3578636394527102, 1656888236046664,
  28140900601298943, 57144853294210641, 67406729788248362, 1823763716912228, 45863234696324115, 56947355870242244])
  (.w [1415220438775107, 31438199248070051, 37424489591472127])) (.w [27917320509793820, 1268880574218526,
  37450877870538751])) (.s 0 (.w [31318077940133570, 2044270307324935, 45912024150004777, 28150766733353303,
  1768152136417279, 56975251232020135, 37504029011947100, 27818092752028445, 37375091313723312]) (.w
  [31155556127712252, 37365322122002431]))) (.s 4 (.w [1162429744488730, 56606089331553453, 45965839513419775,
  56700921809813231, 37257110232712138, 31368448312619862, 27951583792125574, 1306993176929958]) (.s 0 (.w
  [37686255541844286, 31512415873798743, 1446457660466971, 45881245837557759, 45770623124792589, 1251111281619618,
  28028743510198589]) (.s 0 (.w [45659719902100567, 45848123049771007, 899855359037566, 1142752468398730,
  31204965241691017, 27917444977516148, 37449468266299373]) (.w [867707741818352, 45788680702394367,
  31464930458449875, 1144936746133701, 31211837224806273, 65253409325350087, 37450153275787768]))))) (.s 4 (.s 0 (.s 0
  (.w [46123020475031985, 30957368665594480, 45973840052718845, 1884511121321968, 37220890468567876, 1633827375367985,
  27910278037372927]) (.w [37141189617949594, 30924177202323594, 1185002254656265, 1384456660005508,
  46059572879687679, 27780573415652832, 37233803826942617])) (.s 1 (.w [37117712806767455, 46021227411668991,
  31034472666453204, 1333067221712314, 65568628057950966, 27779596425215997, 45984125118252762]) (.w
  [36763753356708943, 1297360363760730, 27817744831729744, 37249186206318591]))) (.s 0 (.s 0 (.w [37391868058977868,
  31007396760912891, 1844511777181447, 46039900157194898, 1489231425548779, 27904230723420159]) (.w [1317298922536087,
  46044021434058572, 37272868170804281, 45928749445143146, 1551824966109065, 31070481445181362, 27911102671093759]))
  (.s 0 (.w [45928249959645183, 31025264256288760, 37250403363948987, 65432764523136358, 37198066945750155,
  1156290666714927, 27908488830704456]) (.w [1196146184422602, 45955616591253220, 65481353177222952,
  31130679922273644, 27927389187080191, 37233994250174741, 45872969793472712])))))) (.s 5 (.s 5 (.s 1 (.w
  [28427551183775018, 3385263320421731, 37846644171317649, 965439928664063, 67039631569976131]) (.w [1133266904552441,
  3078428640317999, 28372038906386506, 57754185017641618, 67053443304027772, 57676052590015776, 1011619417030655]))
  (.s 3 (.w [37669342934603416, 28207464174106824, 57306272084843662, 907646848729087, 67352304642223143]) (.s 0 (.w
  [66941567064662100, 45698324121681608, 67164973727167840, 57411623313950068, 953076949901554, 3616569330200784,
  28239238172508159]) (.w [57323520571417616, 37671768109645601, 865585506439372, 28343554338193407,
  67174529237559779])))) (.s 2 (.w [27930206685626367, 37650868574549456, 54135216476990457, 2572995390832839,
  31353606080086812]) (.w [31400471802707455, 65564911836000315, 45913414058673026, 37566132367010655,
  67254171994075529, 28096507819327487]))))) (.s 3 (.s 4 (.s 5 (.w [45327611401359625, 64794234013408213,
  3970749288879459, 4389250734348061, 1098686994055167]) (.s 4 (.s 0 (.w [1120952104517631, 65140794472195926,
  28030131870380888, 56355955583903688, 40263154114858448, 27953449033362150, 56301942494726472]) (.w
  [65304156476520462, 56372447535118951, 37011569926649877, 56690556788969986, 906478617624575, 1260584759335903]))
  (.s 2 (.w [65171924070790201, 4374682184705053, 930186837098495, 890290351957092, 45618716223441322,
  27902972228277356]) (.w [27984736789574261, 28106699802322951, 1087037431710648, 56454164460400107,
  45543218614690193, 791890069805453, 4375369586988304, 64943341489356799])))) (.s 5 (.s 0 (.w [3956455490072505,
  28358629454403794, 28001476462855761, 1042990617820935, 45470794019373702, 45188072475721727]) (.w [977507641678844,
  28417503468511464, 67304955226984703, 64609994441452056, 45162508830375935])) (.w [988600038848114,
  45347609899781177, 31213761268314629, 64952357556835967, 4135744290794935, 64791897751134495, 28085443983572991])))
  (.s 4 (.s 5 (.s 2 (.s 4 (.w [45752835818654116, 4205632532030457, 1201289638793733, 65392149311302126,
  65577702173234958, 28590410549979951, 1063227744059391]) (.s 0 (.w [3776754653848884, 45903049981494878,
  45549311036965582, 28316288736648607, 28767351084130761, 963928100175871]) (.s 1 (.w [57004250455050981,
  3807402862658459, 65758286360362269, 45569121974222847, 65164070787025871, 930174666229852]) (.w [65071036314155380,
  28388847881875308, 45540833199677885, 37698752634973926, 908196604542975])))) (.s 4 (.s 1 (.w [1187609996951551,
  65621008208706036, 3995699190056762]) (.w [3573069634577279, 56844691743646434, 28841712708572802,
  65784059011268627, 37514457970911226, 1009832710635519])) (.s 1 (.w [57015862872511779, 65179968624941957,
  708635244101631, 45555051602419087, 64819031663362341, 28460934814143922, 1092714895760433, 3841146293601719]) (.w
  [28653773037962134, 65289073323695839, 3864785123026019, 57104512785169536, 670427215036415, 65049266414345766,
  876067690729631])))) (.s 4 (.s 2 (.s 1 (.w [45761969708378235, 1174072260034559, 46057310841836119,
  28320741914862994, 28051390147448404, 65558539688139178, 4325410891269502]) (.w [28520447369214999,
  65115024251281841, 1238737287643135, 37006895371538484, 37323542060859676, 65638859275797714, 4375300521660464,
  28222111003902704])) (.s 0 (.w [28185120169927707, 902218010066943, 28458773137637176, 37002347785768415,
  65487545810681117, 56617111165111676]) (.w [37207012113733700, 28477422744094339, 28854419851683056,
  56930790062057303, 950046765875199, 65412782999984551, 56653859672228888]))) (.s 2 (.s 2 (.s 0 (.w
  [4376606268998715, 1159944660849373, 45804411913847094, 28678701589241108, 28069501064970239]) (.w
  [65423352916718052, 45677664454035413, 67450503041467028, 825595793506303, 45813785341851642, 65184069170606171,
  37473973795491559, 28071983638548824])) (.s 0 (.w [45653351114792225, 28357867730858953, 4296411076372754,
  65316574761861692, 830612315308031, 28120592068461910]) (.w [811095983915007, 65347697699283188, 37465585664224190,
  45645923948734388, 4065857061825662, 65043474648623095, 28270173048075765, 28125102490705460]))) (.s 0 (.w
  [65135632974757300, 56669110300706009, 65210868831204593, 45622465696416202, 56807171472409590, 772657571400668,
  28173061316411391]) (.w [56778930474804294, 45589692644910580, 28189705929905431, 775568014442495,
  28242008540649613, 65044309008330916, 65087816125894347]))))) (.s 5 (.s 2 (.s 5 (.w [28530081750196049,
  36076494288002999, 3645638331430177, 66690055409607940, 759831254269951]) (.w [28457722683279940, 45305455804219869,
  67083884721058869, 869689601289767, 45494767500394495, 66776640019645648, 28287006893256972])) (.s 5 (.w
  [3359765064723607, 45254592929202175, 57352588662606076, 28658651617276344, 36108864808468461, 64527247964656278,
  669919494855202]) (.s 1 (.w [45453552461670173, 67210603252854590, 45161890355085311, 3691199207303726,
  757508922777997, 64974757773769181, 28363655851399426]) (.w [64813219093567677, 45112541852428257,
  28645672898522324, 45340403666644854, 608992002834431, 3766446792845482, 57337676280546826, 28399384279916742]))))
  (.s 5 (.s 1 (.w [45511282558845378, 27943750193799512, 65059081717252312, 31453317203612208, 3833172726056953,
  45327641732972543, 28213257768282308]) (.w [64754526295207186, 45540375223141611, 1032393384104601,
  28245354205937663])) (.w [389647243083828, 64983630334933838, 28127912620195839])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [31141811792899747, 1120333629227007]) (.w [435982788855342, 30776225224138020, 27936119030357396,
  1225268270202879])) (.s 5 (.w [31203316228005376, 55042870296332769, 1523105998096138, 28452818556670928,
  1061990793478143]) (.w [28026971479910213, 64912776599980088, 1285783554780803, 28173336194318335,
  30988021007934240]))) (.s 4 (.s 5 (.w [37726602309262776, 63115477275849886, 54451078035301851, 1008595760054271])
  (.s 3 (.s 2 (.w [54304845697750872, 1275559846772125, 28034356222467021, 30728672993064962, 54119810561324480,
  37422015690309631]) (.w [31104977949497559, 739627728109567, 37348492468217571, 37404026113544511,
  54179653461665935, 40107298102361720, 28266868491319618, 927533289735290])) (.s 1 (.w [63146992931401086,
  28615564467410275, 1208020173920731, 28046374839396491, 649441209400030, 37483450902511615]) (.w [37410276349467666,
  37517550467984300, 803773296261364, 610392095155244, 54240076829294591])))) (.s 5 (.s 3 (.w [31486783649494711,
  67281796939679723, 28205175501589458, 867858271698943]) (.w [67178444430720173, 663341809541925, 28376736941041884,
  902045209982196, 67423908497301248, 37942359568154623])) (.w [176288080470920, 31141812606134746, 37790510014991443,
  28170106378911743])))) (.s 3 (.s 4 (.s 5 (.w [30555498442140608, 20658793161749207, 64759044959084209,
  40390285109157285, 778873842602790, 1011756855984127]) (.s 3 (.w [64706879888479410, 40174368277361222,
  48696133322106759, 65084839468512612, 30354702305420540, 1103703515856895]) (.s 0 (.w [64879364951349320,
  30287216720137917, 30439774321478008, 28146622373218728, 37058837855417749, 40214775691611441, 931698665586687]) (.w
  [40313869206442280, 689881818851628, 64901980456586639, 37034718072916318, 37121374461373547, 30472347494628796,
  840164322574335])))) (.s 5 (.s 0 (.s 5 (.w [55015453075245295, 45204239218694555, 67199745607568809,
  28950098861247579, 842294626353151]) (.s 2 (.s 0 (.w [54862993957780902, 45454393424110049, 30916755328813424,
  28582620285744284, 30692455853180638, 977259678662655]) (.w [28613525100645805, 30752723292795867,
  55077502506090551, 31282274376703595, 45317945074797129, 940219880701951])) (.s 5 (.w [28812559980730402,
  45356523682568327, 30834223064737176, 64530139684181537, 30542786349805446, 48091470722619061, 1048599605811687,
  861123762978815]) (.s 1 (.w [28459030052557489, 765735469310308, 64516868416733183]) (.s 5 (.w [28743028381456209,
  30720564447231442, 1038282574004223, 48046047106291820, 54874224409781599, 47966401649252311, 28823888370840304])
  (.w [54893603343075774, 40429454915667775, 28725280149405444, 30634529156659341, 28834091234451317,
  1082194319638527])))))) (.s 3 (.w [64532817603057578, 30921840634258640, 28711001035157778, 45238306413215743,
  31326529667178367, 907676490245499]) (.w [64532550559597445, 31188129345145071, 36039465160059550,
  28496735384404708, 784501546418175]))) (.s 4 (.s 1 (.w [30799865148631422, 64715378533907433, 30448913660147224,
  872097025543156, 1177796738965249, 28137533346938879]) (.w [30485750329333875, 28602512453568261, 45461936039204649,
  64785720370670608, 28435554004095566, 1129279543857025, 910670505705471, 30791415106486768])) (.w
  [39183022024126304, 64608093215209116, 30821236252588249, 31058318762196864, 28254012860006399])))) (.s 4 (.s 5 (.s
  3 (.w [4390144299757842, 190805820200525, 28457292118496512, 37323138960950705, 37524002358094758, 886962286231551])
  (.w [28898491898439498, 568035194699775, 28535230895588832, 37615646322168142, 4433780909181785, 847152659379372]))
  (.s 3 (.s 0 (.w [28283023515322740, 40385337418749793, 28861357105332886, 1126179472367285, 37190717426149554,
  643695338586111]) (.w [37579453818072935, 37381834657649028, 1136904313163065, 29022230677179821, 46149183270433635,
  28483055891932600, 40351870922564618, 547556790632447])) (.s 5 (.s 0 (.w [992516901176688, 29009039153147551,
  46027215587801723, 575113300803583, 28461264583979633]) (.w [716996458516970, 28576972699691679, 37397070520254463,
  46151456852363773, 40277791000362520, 407473620487504])) (.w [28353574837823713, 37330122164817364,
  54104630740647935, 111730846436029, 40281158385785339, 362276749911164])))) (.s 5 (.w [28514201799767443,
  9325039182932870, 31185379608378819, 582535004291071]) (.w [547969107492863, 9019123530302382, 64703030883551140,
  30984375366628859, 28273496115732941]))))))
theorem root16 : check ⟨false, false, false, false, true⟩ start tree16 = true := by decide +kernel

def tree17 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [66550071651685018, 31399784711737270, 1201972367589375]) (.s 0
  (.s 2 (.w [27777580727795711, 1521097047948868, 4126811105647489, 30913391886613470]) (.w [40237865456114131,
  27774065285494680, 1252578357383133, 45960367822138459, 1273142153825008, 45972642741616639, 31010627403312975]))
  (.s 4 (.w [65738843526025568, 65865704483968760, 1228017049272319, 46070749401926673, 1343493242662165,
  56401307477662323, 31061275473963910]) (.w [27815800330685612, 968944621977599, 65397590753064540, 1357092046038054,
  31021486483298802])))) (.s 5 (.w [45086926449190385, 1455220282926117, 1094632544927743, 55109879327247636,
  67522109441346555]) (.w [45491652275964931, 27739991174021119, 31171707028744745]))) (.s 4 (.s 5 (.s 0 (.w
  [3877709888700527, 66553233033385583, 57030505821908371, 3764521884656676, 1412146961515040, 45839807993085951,
  67010566289056580]) (.w [1114309814604915, 45804829779427327, 66958135523868002])) (.s 2 (.s 5 (.s 5 (.w
  [54341882080733584, 57033664873161274, 1957546621916702, 1687859906394380, 67360550050677156, 45877053949476863,
  31495511083177460]) (.w [45979033652953087, 37370005027614374, 67218574912764500, 1790118580302213,
  28033575053408682, 56895743110173203, 46116972385293148, 31287704330569190])) (.s 0 (.w [27762540836047065,
  37146246292125072, 1573271565317326, 56789846119932500, 28023140550818510, 1951453332834427, 46196187199438847,
  31036122534608508]) (.w [46160521791012863, 65754304237499546, 37190435150884497, 31122160153819190]))) (.s 0 (.s 5
  (.w [67463972321651921, 1449942646472729, 28030900652369925, 4158765480806839, 31504031837266084, 45914987100635135,
  45941861556600759]) (.w [27818084680303553, 1529088197023803, 31214654350861047, 46055793308467199])) (.s 4 (.w
  [65490487762795579, 67518947935845898, 31062097660760010, 65865909342244975, 1345761666130455, 1003416473851023,
  46017379120971775]) (.w [1060940011919027, 45672361951181567, 45957180859351039, 65622514854358343,
  31394701010434452]))))) (.s 5 (.w [27841400836777008, 45660999914618879, 3418319713500547, 67231909455033807]) (.w
  [27976919953683452, 3361001835560350, 2771663311531944, 45901243205287935, 31432152501320054])))) (.s 3 (.s 4 (.s 5
  (.w [45445864011386255, 4486420373076195, 1057370970929287, 45248820493156351, 66850513708403438, 4226728968072409])
  (.s 5 (.s 4 (.w [45722416227063817, 31325018353426328, 1195237858869247, 65179158238370953, 56381315801607082,
  40374894060343253]) (.w [27755980287966093, 4503600878897551, 45765893461677101, 65131043362921003,
  1199450620723815, 31334707959201842, 45587470074511359])) (.s 4 (.w [45813282275065855, 56305309558729954,
  65697131850928763, 65291417175051564, 27851144375226255, 30811820816262553, 40185845967105409]) (.w
  [45865345274717310, 56455662466870455, 31045604810898785, 65148551165459297, 27734837213265919, 65315472845416045,
  40488004791548024, 30704276502181282])))) (.s 5 (.w [55030832999850944, 31405488389798414, 67116389038777901,
  1071694889447027, 3849390878538465, 45259884328910847]) (.s 3 (.w [45286478766407679, 31035296278286222,
  27906598851988078, 55806132847544486, 30803163567709534, 45457336101746583]) (.w [45194086148415858,
  28129905485021183, 45390947863527665, 64879861577529751, 4306375098996034, 28030818309863504, 30954897339044511]))))
  (.s 4 (.s 5 (.w [67162226221298758, 40166053155190642, 66318146783758275, 946278314717205, 45650210956771327,
  3995010220820772]) (.s 5 (.s 4 (.w [65560677408191101, 1131259970244582, 45990784683474943, 4382862016039693]) (.w
  [65256364103058755, 31140369046358302, 45790742286696447, 4394610832827486, 45679088320196932, 27964499931181200,
  4204945361941636])) (.s 4 (.w [31194313724961501, 65062302165095040, 65582108801526874, 30575837847128838,
  40402999360601391, 56467489496849211, 27810331561683154, 46002123397136383]) (.s 0 (.w [28015212678348799,
  65304546812735973, 30563471646180020, 56465840329416693, 45818886809061892, 4252843071365741, 45906396851106697])
  (.w [30725097487871204, 65124970014872625, 65393056767417126, 56453681037122079, 31125044918473067, 166387824251036,
  27926231617204102, 45869013770698751]))))) (.s 5 (.w [3981609656681231, 45410379982962687, 56896292385931152,
  28345768560405161, 45684491094441537, 3466836319088009, 67151510137612505]) (.s 5 (.s 0 (.w [9086375642403117,
  4195599746854760, 67508021223286509, 31053026335449541, 45600792073086300, 28222951656521727]) (.w
  [31026363156917647, 28214523118110759, 28063388024493, 45515314623938559, 64878477554561867, 3760192661318503,
  65184962025829916, 67529049547357535])) (.s 0 (.w [2780253124790083, 45612152659036486, 30856970565704187,
  75267693661315, 45879698422557248, 28112656896360447]) (.w [45713873080088994, 65050348519540745, 56291012233924522,
  170355582828543, 28305006092024209, 28014759276344986, 31320826222924616]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [45447150830934331, 31282137085604592, 54803241447107236, 1110575463530495]) (.w [39774766657291045,
  1169124457709567, 4488206615040359, 30806120942353761])) (.s 5 (.w [955338165583871, 55204371432497131,
  31365906945035051]) (.w [31037976301535231]))) (.s 4 (.s 5 (.s 5 (.s 2 (.w [1102604004229119, 37851361888543092,
  46925749854306747, 66938064272107560, 1005061225957771, 3758959269814751, 67185658376881795]) (.w
  [54804150234324124, 54451497495441525, 66695140981248592, 893696794951679])) (.s 0 (.w [4408629345883952,
  1017074126912411, 1168794308922942, 46034838541880765, 54423832710086655, 67110617314869741, 67450296755917415]) (.s
  0 (.w [28705038155427328, 37587095468192281, 46008194635397779, 67185935274618544, 1028730566737919,
  54391033690572427, 45904267845640689]) (.w [28918461678680443, 66954144363758666, 1170318006123766,
  37528599598727167, 858663574234210, 67347287168538199])))) (.s 3 (.s 5 (.s 4 (.s 0 (.w [46154309841001326,
  54141739258085375, 1028104328128445, 67398001558574812, 40487935377628185, 31224550116661722]) (.w [980420774592511,
  37384624470654396, 869716902582095, 31503619806078890, 40331255693412675, 46172130881485832, 31316221842183921]))
  (.w [54380668090650939, 663967584223231, 46010467329820800, 37602899118141696, 4358808240785988,
  31149303271029059])) (.s 0 (.w [54227556231394548, 54082794630573154, 40230718608910829, 28439364196661440,
  899871642713431, 46179557086068735, 30844396209371795]) (.w [46122863517761535, 345134940186107, 37413316506131709,
  723732767776678, 40183302579099557, 37253053938353991, 30915588895384534]))) (.s 0 (.s 4 (.w [37401884361450899,
  1043681203300896, 1216353729162759, 46214324676293654, 67547878740314614, 54252515054583807]) (.w [880872415397972,
  67273550291912105, 401948433786398, 31164008426888410, 46012670559923388, 54338345681027071])) (.s 4 (.s 5 (.w
  [1018264832574351, 37405627261916870, 20715486955472954, 37567702505761192, 66957922021880998, 46131453452353535,
  67270252027640034]) (.w [37431586987132702, 46189383971241983])) (.w [45945200985414636, 808415924322303,
  37740346985671232, 37483058027285322, 46132472027348096, 31128824963023394]))))) (.s 5 (.s 2 (.w [38058220605931519,
  67469885108840597]) (.w [54831096071755859, 28560784994786379, 54656554485655321, 718393409798143,
  67362543098989321])) (.w [28116230309150719, 54537956204062657, 251975526994375, 31262141602940006])))) (.s 3 (.s 4
  (.s 5 (.s 3 (.w [30392976483909348, 45428521924820991, 20529258156607535, 40428561942346991, 29957640813121247,
  40186737748873932, 1038620353169392]) (.w [31188884752310181, 20465422041463030, 30402391450533340,
  4037751304697181, 45201287465766247, 39956322012289994, 949084693200895])) (.w [1234888996945919, 20664984354231563,
  622566980136287, 31390370343266627, 30474762040053171, 40193063018184991])) (.s 5 (.s 4 (.s 3 (.s 5 (.w
  [47822160392910578, 907076620882345, 55030779874190219, 31007739856641413, 4118495909063179, 45135720911870010,
  45208413440835583]) (.s 4 (.w [47974857122460857, 30487811292200110, 54962955304283438, 30884251695889860,
  45241055192285183, 4033902231058670, 989758797821399, 45415687653399326]) (.w [30495848471187990, 54998278500722937,
  30827352665827447, 45265175728619519, 823288260784116, 47796806065816751]))) (.s 1 (.w [47546733553552810,
  36060210162465507, 819273601646591, 30732314569947447, 3807816089791652, 55232961666782839, 31368174195563269]) (.w
  [30651292179673268, 55179075173255990, 47779556224202201, 654484296433663, 3971711043622532, 30958331991912308,
  768775033285837]))) (.s 5 (.s 2 (.w [55126941399234399, 28650132263340951, 45124987996078079, 864258569089730,
  645369690279996, 67476479387532331]) (.s 0 (.s 0 (.w [45137838538227711, 28714853861385906, 711217964348639,
  28866462978323269, 31325223805228938, 3904298064737585, 55153165514675028, 55218242542944228]) (.w
  [28653966110183900, 67441569584309865, 29100229406002235, 649219921974368, 3790635377927391, 45126705982996479]))
  (.w [614503038194739, 28644272256925832, 67544373744141739, 45108151724277759]))) (.s 3 (.s 0 (.w
  [45201472773685247, 55129966651089131, 28459627380187407, 45464058445948665, 47795847497982422, 28790645120358133,
  31280900619705272]) (.w [45267787068735487, 31346735563227836])) (.s 0 (.w [3995763456213023, 28676678145560530,
  828946378763621, 31079690817261151, 55143569975438040, 47689749123431421, 45165532487352319, 31429815453872926]) (.w
  [31483622108168191]))))) (.w [39995216888737320, 28442840131977359, 45450924474236927, 811452610999504,
  30680019550177870, 28548553904016246, 996712081215459, 30812991857585083]))) (.s 4 (.s 5 (.s 4 (.s 5 (.w
  [20305028151934242, 37710324306439905, 988170476286719, 28870096424407933, 66338904872998103, 656133563875327,
  4126608333789061]) (.s 3 (.w [66555157937268348, 37499976912552237, 863185347280895, 4364582990361659]) (.s 5 (.w
  [29050080944144082, 54466314926582635, 37607764435927039, 45898527833837239, 28695604850097214, 66484173333079363,
  929624816370762, 4185430942764626]) (.s 1 (.w [37979610831350407, 45920003622436863, 66473451781590567,
  4282393379803327]) (.w [28844756846869490, 37664877250226903, 4471095733751229, 37592646151045119,
  67027810458759977, 934204343368771, 45948847253217910, 4331802155731545]))))) (.s 2 (.s 2 (.s 0 (.w
  [54349223437731897, 28390008786934242, 54703592462566201, 45780821739920676, 676268370558975, 4068743393146064]) (.w
  [66877657354938925, 66840273936950027, 741942969296983, 20383160217344523, 751261420612594, 45813350994542591])) (.s
  1 (.w [20318157010559514, 45743251738697751, 564324342956031, 4052938508726675]) (.w [524529985482092,
  45876285958327941, 4251537699491877, 20336842020657457, 37753739614856004, 605693467951103]))) (.w
  [37554245987256299, 9108047246577828, 540272526098431, 4033835549728028]))) (.s 4 (.s 5 (.s 3 (.w [515308582202469,
  20708892338018895, 46088503779393535, 834920650617926, 37484791964407676, 37341503972408919, 40435779145424506]) (.s
  5 (.s 0 (.w [602396696491558, 1103085410590978, 28592126648559393, 54341369338003455, 4428970969575226]) (.w
  [66986509012230240, 37516986007158783, 40493501529833095, 28776429593233984, 1076712344147060, 46009400570582729,
  40526350355919256])) (.w [46050227030851583, 28724954513452913, 54264425915332919, 37553005396341319,
  37371283649887614, 37204776392834, 641791685653148, 40464640351040758]))) (.s 0 (.w [46132474777742260,
  123557619171327, 45933906058424486, 692450245468867, 40315725691618338]) (.w [322431784845311, 37342327627836750,
  46011027425730287, 20836707621130852, 40137810861682020, 46099027228896134, 54232659530674950]))) (.s 2 (.s 3 (.w
  [332808425832447, 54495927534491195, 67459711843899931, 4333176457594777, 46050015508038693, 826758336938869,
  573659822048985]) (.s 0 (.w [28432509119148916, 914133728338509, 4467109903255909, 559252942108100, 230027270366058,
  31463418719199146, 45957249578827775]) (.w [456228606050303, 4377087526428117, 67450502970974843, 45842231231858974,
  37629636212358035, 45922173819607850]))) (.w [198805446197247, 4403338685600721])))) (.s 5 (.s 1 (.s 0 (.w
  [28617142442831771, 3623924654056929, 54604042582197252, 3900380802114153, 401940219428863, 67340209758690265]) (.w
  [10758034563528, 3625780270994981, 325455441821695, 67287983351972469])) (.s 0 (.w [28648746638229499,
  3736622727760334, 28453105537811261, 54740087047887344, 67498538232788350, 54849076304190626, 472652560990207]) (.w
  [67053167232839021, 28639118987816987, 9427008770608346, 3865951815467330, 394312357511167]))) (.s 0 (.w
  [363092609084948, 46022211691729910, 31103948561720794, 28368499508248575, 4300190833193780, 45806717988413231,
  148399829679672]) (.w [45861737461850395, 31366662082790104, 118197499985919])))))))
theorem root17 : check ⟨true, false, false, false, true⟩ start tree17 = true := by decide +kernel

def tree18 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 3 (.w [30728464375270532, 27120076542746166,
  3597121747185861, 45061697358004223, 30118304767339388, 1246293965712641]) (.w [36303290357064586,
  36062910381955328, 30883701329676625, 57147464309954757, 31345908355776271, 1023517730086364, 3514727624851776,
  1158404219338751])) (.s 3 (.w [36069578857460732, 45350954073295296, 3601794505736041, 64512271965665158,
  30967539924135091, 1377207033266175]) (.w [36080681483588529, 56836093560391268, 57276862288974242,
  3806509650270269, 31171980371607823, 1289246103044095]))) (.w [56670356138623948, 1447713216397311,
  37150174937681811, 29240620264078049, 30690125759904048])) (.s 5 (.s 3 (.s 5 (.s 0 (.w [36044254343022936,
  2041244594882641, 64294293105198976, 31250319528562876, 3267613490430990, 2805954235656638, 64086147668540626,
  1318932916994047]) (.w [30387616416624862, 64213067922047649, 1151147716737045, 37725963325202575,
  36039448537858047])) (.w [1363256979488767, 64506752418739988, 45159616925519415, 3590799573020845,
  31135009550833294])) (.s 4 (.w [1093739191730175, 31183800156165101, 31096388516390814, 64285122899180777,
  28029851285275268, 3524280977462530, 47732755315989832]) (.w [27475566446156057, 894679629812884, 3356465866988740,
  64264874095542271, 31466374681242408]))) (.w [56945026915662932, 64780417880961872, 1951633139302399,
  30954842326514871]))) (.s 4 (.s 5 (.w [1154006172827647, 27814005174701826, 31473795346996018, 57164106604271614])
  (.s 5 (.w [31048354698317424, 56981311649361135, 37412394963566591, 1702280864883381, 28007638872754229,
  2002637412873866, 56870319661027956]) (.w [1911782069124431, 2627422787294546, 30900539098941117, 56627117923959045,
  2236832994504079, 45939108705667696, 37223278963589119]))) (.s 5 (.s 5 (.s 2 (.s 3 (.w [1045154521677823,
  47464069987060559, 3322728131488553, 57639632269060801, 63989250188821081, 67331482315679792]) (.w
  [67141819053630753, 47163592026998601, 28480993291665407, 57587641363076962])) (.s 0 (.w [57458562931813238,
  57524593910065421, 1094038713229496, 64112866613002239, 67465209625374320, 47485246456534254, 3237380609069953]) (.w
  [47238946344948322, 64198765958922239, 36350723226422774, 67249705676553976, 57480148341736070]))) (.s 4 (.s 2 (.w
  [37754343079804927, 57246423647231112, 1070064618795734, 67517163247950046]) (.w [28399491992256511,
  31209780607472203, 47564783402943497, 64384977085605823, 57252732434923379])) (.w [28374959139061759,
  47568035027351524, 64216817809441719, 57504186876369926, 3198206755366429, 67442670378997389]))) (.s 3 (.w
  [3437349801391473, 57119423491423433, 28063385031540735, 28456263281535999, 37368794490800956, 2812344743118991,
  31144493757092585]) (.w [27885203765047400, 2731138110787155, 28304109358546943, 57143273373556703,
  37620378775959587, 37276879403323494, 31191772973652555]))))) (.s 3 (.s 4 (.s 5 (.s 5 (.s 1 (.w [57167253311688565,
  36154828539297791, 45095934401542239, 1272930666776561, 9992774628571351, 3833929444085734]) (.w [3770912813937524,
  64609856267799876, 57268407001556321, 1056630674292735])) (.s 3 (.w [36044034377162117, 1407100005646335,
  64564930257707544, 3818398399221875, 64750172047624662, 30656377147362297, 56789983992515731, 31039557412279352])
  (.w [64562146281590505, 1213998276018175, 4190513735421525, 45076912813308860, 3771806554642917, 998787783323364,
  56857758023139269]))) (.s 5 (.s 2 (.s 4 (.w [1540338862202492, 36849593398633207, 30366315677317433,
  64704128990838783, 56639870752658364]) (.w [30691977296148642, 64822833491583699, 1343016302783556,
  64671349800435711, 48393290726857010, 56746454218629220])) (.s 2 (.w [64786523258067981, 1382503235764762,
  28345411416025615, 40523463908267182, 64764808288796671, 56568611714854896]) (.w [1477679526069631,
  1251206229996778, 56606584208833761, 28373899144280335, 37080700047236992, 4425603509673133, 64876821035876351])))
  (.s 4 (.s 2 (.w [30245518184564321, 1594869930996816, 37538983432731985, 65094353220574224, 56500054260711423]) (.w
  [65054392163762175, 56379390503614627, 40249684989330043, 28062520374565422, 30038731134155618, 56386306623652488]))
  (.s 2 (.w [64839611267107584, 28032760267504915, 56601278049943551, 30480142482986284]) (.w [48431907170351181,
  56541784486261024, 37029440573204655, 27992672689979391, 1173667129201409, 30132944881924959,
  64960639511044893]))))) (.s 5 (.s 4 (.s 1 (.w [64588377617152450, 3302111881549865, 56929832283978642,
  31341166713327789, 45116466780962815]) (.w [759790581685710, 45067543216999214, 57282563846920269,
  31269079947830140, 57028028283036617, 3538985226450574, 64462305152204799])) (.w [64525832491480977,
  64217310887529826, 31219740099142756, 3393850994237289, 28330316559290172, 36054841700646911])) (.s 4 (.w
  [56912783621803046, 64585537015593569, 3977346988462266, 28035484923985919, 30692320879737701, 30883426958371057,
  64709605772583651]) (.w [2359559138209544, 31015575694725905, 28155194252460031, 36155138560898592,
  64599859989894779])))) (.s 4 (.s 5 (.s 4 (.s 1 (.w [66029663872350272, 974923216453631, 4026962007686839,
  56914042866291882]) (.w [932523299307519, 29082024937815338, 56968530792638980])) (.w [3901823747334607,
  28612455918284208, 64922313621165485, 64751972165948711, 3734079206620892, 672076482478079, 57068031451317159])) (.s
  0 (.s 1 (.w [28116230309150719, 65306262227007684, 56716573750464814]) (.w [28182407165247487, 56844962899942130,
  30754714867854656, 724870156810642, 37208751609091494, 924282225344352, 56763187991039693])) (.s 1 (.w
  [65259585987608525, 30767293553169506, 56752873215623167]) (.w [56930585082993326, 56814800752830127,
  450731047911423, 706113331575796, 64984928671910048, 28367955248038852, 37201675009631407])))) (.s 5 (.s 5 (.s 4 (.w
  [45104006572717995, 57425984979741014, 64461411799007231, 593307892629035, 28669157343939556, 57382755996339026,
  3456937496614695]) (.w [57516416972140159, 64312618110122351, 66955516658636589, 28605879933358049,
  57862967965627193, 36054223225356287, 3336745664184974])) (.s 4 (.s 1 (.w [56945014064362471, 57365853391470699,
  64612938245210111, 28343104005133477, 67441157488717122, 3594239324755402]) (.w [28323443942430078,
  28824128804403675, 848147726385349, 64426296146395135, 3574788074032146, 64635997519792821, 57146165253165525])) (.w
  [45147468983663649, 3443123193992207, 28554426357323222, 67364810821710710, 57303388186058678, 64497833121677311,
  28495917218068269]))) (.s 5 (.s 4 (.s 1 (.s 0 (.w [4106675962309567, 28136983591124991, 31229223216881723,
  45726515518300181, 56860369224318686]) (.w [28364994814935039, 64922601423126533, 37321483649849276,
  31366182464091620, 9116628756101239, 65071674052857062, 56911151632404829])) (.w [64656117218371621,
  64871542087992740, 31373739849639659, 30775125571094196, 37387534471822761, 57013740115016503, 28298955397791743]))
  (.w [9101108659711343, 3184186995235240, 57421720771659230, 31340824489102494, 64695136460778680,
  28349120615809023])) (.s 4 (.s 1 (.s 0 (.w [45779344209063420, 2862719502441802, 65233007593456045,
  30873807528270429, 57001160620835463, 28113618969034751]) (.w [65067915171724914, 28203778922512383,
  30764131346599079, 31033579721767838, 122740240831173, 37147081176652960, 2845132434557157, 56762635419927871])) (.w
  [56978894638120104, 37020069927036640, 28160073335308287])) (.w [2710575757557551, 9305589289168302,
  30955377524054124, 57113719447289772, 74123133023496, 28227212264079359]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [28007035592054650, 37356531456192253, 4078638659253209, 1061922074001407, 30674246668854852, 1168811026910729]) (.w
  [56698733903036493, 1378787581231103, 37209605531622316, 30557978650075348])) (.s 5 (.s 1 (.w [1059929209176063,
  64241414006923572, 64344465318432210, 47807800934499228, 31089310646603005]) (.w [47634908139512168,
  906781763941163, 64091701014167551, 29816081846300172, 1156465205269245, 31043339130773243])) (.w
  [30832848663478271]))) (.s 4 (.s 5 (.s 4 (.w [29532481511273935, 4212916844824463, 1128992283295743,
  3517543946583529, 37508940241888642]) (.w [3642548352690402, 37755933293980672, 4006758293575452, 30999700686086367,
  1000418142322687, 37621974264689590])) (.w [4168111243071286, 54453115232125161, 1324433691199947,
  47586795116153249, 30690532397866589, 37371438155431935])) (.s 5 (.s 5 (.s 4 (.s 3 (.s 0 (.w [31465961938023764,
  28576792788108505, 47450950154460379, 64199319183627390, 1251454982941264, 57506935655409053, 3490677885457145,
  837759140888575]) (.w [29521131828310683, 57426194699159949, 471415610408959, 37765140304038816, 833973053281248,
  31375460165609510])) (.w [3370353289272856, 31388858730431332, 57590839853592558, 37839005475143679])) (.s 3 (.s 0
  (.w [3233806098854140, 31434969110932501, 57575181818708160, 67230671144128981, 904613444784516, 64075826815041535,
  47429561262100245]) (.w [63987934604296191, 514362481454488, 57534011625910156, 67479435652844286])) (.w
  [28631983469403015, 57619977149936019, 67354984081863792, 3206047595242142, 64027654461849599, 67042791043092275,
  28876277748164299, 47250697352889177, 37919518057663589]))) (.s 4 (.s 2 (.w [37754343079804927, 1091482862200239,
  31352026226984475]) (.s 0 (.w [28452979139701355, 3406298338235174, 57328904662218044, 47650382996080614,
  28885494039783967, 47904503009060549, 37663083614699519, 31186965425902977]) (.w [31200089641368620,
  57473267732398841, 64303510429086326, 37649339719352319]))) (.s 0 (.w [47547438590960898, 3198209425052495,
  64362946003003236, 28379494624526335, 57548651010554347, 28647998935912890, 31439162792206911]) (.w
  [28982782910791679, 57515258113019411, 31490432701659503])))) (.w [28257173955936255, 28464751245077755,
  3760810968442030, 37464067761928385, 30579070512031975, 31016743760660552])))) (.s 3 (.s 4 (.s 5 (.s 4 (.w
  [37095745007877413, 64741512508518121, 29949671356957790, 4331320370416001, 37369730023627093, 1107070770216959])
  (.w [37392331407453772, 4022632704640197, 64543965360506911, 4087571987747348, 30556597940664849, 30618994917433805,
  1027837213540351, 994591971040541])) (.s 4 (.s 3 (.w [1306494691704831, 20823447705448054, 30139822155827243]) (.w
  [4427802165577581, 56422543823957066, 40348297625663715, 37120027527445284, 1045841716445183, 782589762918624,
  30295466005179556])) (.s 4 (.s 3 (.w [1214548031832063, 64633914621838730, 30278564557261065]) (.s 0 (.w
  [4284728936002478, 1105617889070822, 27927577842418624, 56828742838247634, 56649456864462593, 931492507156479,
  30391539818268549]) (.w [64640153823850535, 982757236801535, 37191824507228424, 30463209555580506]))) (.s 2 (.s 5
  (.w [64686468085317631, 4091561465287404, 37302670098957190, 30534616988630850]) (.w [28108671166709759,
  30422543374004164])) (.s 5 (.w [28127187734078465, 4194638982233269, 924335463082365, 37263074826059389,
  402773557922204, 64793395591118847, 20356428256426366, 30514889537741880]) (.w [28108465008279551,
  64952577946593627, 30394563416594668])))))) (.s 5 (.s 4 (.s 3 (.w [671852193186307, 30118171694871209,
  47922769234619225, 4048882897057315, 55046230392368034, 64438390774300671]) (.s 1 (.w [28349190324744376,
  47755364321157921, 724361796490256, 3922646430399668, 30912495858012863, 64380528974888959]) (.w [47772821443297630,
  4098498454978299, 55237956484611151, 64309283717293651, 28451518652222237, 750485405433855, 316255714838838,
  30833468757593099]))) (.s 3 (.w [47872257412141416, 28959158623555411, 29587860514390707, 30832093562458025,
  652993747079114, 64353041184194559]) (.w [28763575665075965, 505857509055872, 47802303379180087, 368190926265650,
  47633938315356915, 31130679125889898, 64282191403679743]))) (.w [4187078078905188, 30889336882679364,
  28291189746325569, 28400346741067883, 64656712551890943, 564189941964117, 30704486507512248]))) (.s 4 (.s 5 (.s 3
  (.s 5 (.w [29725574706461421, 37683916425535566, 30843362973060479, 3607841383145664, 37381150887993671,
  3962503740147698, 837346824028159]) (.s 0 (.w [56957591008775052, 643983707324178, 851228158328831,
  30985887561397966, 37404880356114369, 4030949624047898]) (.w [4219376670293330, 4028680440629410, 866869671269064,
  710074150868962, 30968570288193561, 37422840324030463]))) (.w [3569634016820848, 405376193265663, 37463310949983691,
  860101397138486, 57361246968694849, 3912339069552215, 29097905446240001])) (.s 5 (.s 2 (.s 5 (.s 0 (.w
  [4160965911252051, 30729907925589870, 30836149931215817, 56866342210934386, 28629358641938431, 37374309416571007])
  (.w [56958764785907364, 28604994019565702, 4143649025672525, 30828316313052913, 37425039347286015,
  37364322567940639])) (.w [28309421970933163, 30563882211517587, 183568778289063, 30679810948343191,
  28461913642153450, 4239305506426165, 37299969899626495])) (.s 3 (.s 0 (.w [56765044663925738, 28337378430599132,
  37243086782701468, 30654316301174459, 28463817224949027, 521168511565823, 360230561291818, 4314621970857280]) (.w
  [56778508896708556, 4356471771023626, 432823374012837, 639709608935423, 30772444793739385, 4126811156810767,
  37298708465268593])) (.w [62259845922815, 4208037747832041, 37327156264159592, 28657779440717232]))) (.s 3 (.w
  [28233861963741148, 30576250457833801, 4379011570503540, 30341370236374415, 40401692562297974, 354489127480670,
  37172770148188159]) (.w [28353056916698522, 4360044763941421, 28474782084613376, 54055542491955062,
  30153354376414450, 194338680209407, 37258667410785055])))) (.s 5 (.s 5 (.s 3 (.s 4 (.s 0 (.w [64284550065670021,
  31442528380423032, 57523218996056744, 3506483143765896, 28766461803866385, 646993873469439]) (.w [64320481536925955,
  31467198718867435, 57472299118374241, 37603644443020399, 339568363108093, 3647012150904240, 593117803708415])) (.w
  [395343149662207, 3486759250356004, 67472218921067357, 57491676382556053, 3339012038576002, 64190649161894609,
  28765164791332883])) (.s 4 (.s 0 (.w [498010047905791, 57513670129518194, 29688464435025343, 3366088368733446,
  3733531365507708, 67338216320964612, 28909707145271920]) (.w [37710033841910245, 57554624781737123,
  28910088178231768, 3303826727026194, 38031283015277885, 31445208257458962, 197372202150787, 444408856051711])) (.s 0
  (.w [3363551559366139, 28789475022733311]) (.w [64087788705683005, 67256646110125121, 67020388681626839,
  57607678537140083, 317415263043583, 173583908524913, 3274346336622869, 28824335094090150])))) (.s 3 (.s 0 (.s 4 (.s
  4 (.s 0 (.w [3548057186466988, 886206371987455, 28403324617117026, 47879127852331955, 31005405374880032,
  64354623482922976, 57306617293995544, 3830081496028185]) (.w [829945274526365, 57168767205915601, 30993172884889732,
  3572246227970455, 64393861927997343, 28411543962998270, 589613110394879])) (.w [64386795256634591, 3652374722048473,
  694341592940543, 57212334306535980, 64360480341441817, 31163389481077839, 31258911089047988, 28499117564032680]))
  (.w [31200087042740329, 64300712768441229, 28580430374502399])) (.s 4 (.s 0 (.w [64339854840073647,
  28628335653367058, 637897767066784, 31285023838018426, 57260024726826352, 57145126712493087, 422624781926399]) (.w
  [64416897906486251, 31165107638730273, 57291155229117307, 601139383189133, 37494940325467679, 31466305266471533,
  3686181585457763, 366343530479615])) (.w [31267431249569093, 67359794679931265, 57487416076095658,
  64347938887654212, 28603382679732223]))) (.s 1 (.w [37589272215373334, 30119197005222796, 28625716509671423]) (.w
  [420357039194111, 31431465230673096, 37701892978481869, 3681442558194685, 28699930309339578])))) (.s 0 (.s 0 (.w
  [28564077898244429, 37514117206869462, 57007960165612703, 30835461502863304, 3804379316056972, 30531033686887089,
  28336957268426751]) (.w [30756707814088794, 37477428118577900, 30859926346888279, 429672568986717,
  57013047023426040, 28402103332372479, 28445331602283509])) (.s 1 (.w [28285280129174758, 56988512343212609,
  28446524942176609, 37411295451938815, 30927271559351815, 408938822805394, 64579632093906700]) (.w
  [30847143252637500, 57861799411711]))))))))
theorem root18 : check ⟨false, true, false, false, true⟩ start tree18 = true := by decide +kernel

def tree19 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 3 (.s 4 (.s 0 (.w [30056872733287927, 30956612823147608,
  3603238715480498, 1397754156810239]) (.w [30632463171214245, 30286258133697538, 10187021170935685, 1288421469323263,
  56868671646638659, 56765105839370980])) (.w [27073803185532622, 1437621028069680, 30190188543694112,
  1180188293464063, 3863134979420536, 45067803475060291, 30540523133566033])) (.s 5 (.s 1 (.w [3919896427263075,
  36250036669627494, 1159641169919999, 10213999396257378, 36162492507509229, 1238409937809311, 67545954782800312,
  3722261994044586]) (.w [66750183035163099, 27118423506943999, 3861968149969923, 10205775744799043,
  31151021642356788])) (.w [1377687874717943, 4000506444060971, 36431149555253247, 56968584169512552,
  31153083597085194]))) (.w [56679156914225850, 1452867177152511, 29671903617556705, 30780837316650260])) (.s 5 (.w
  [27230753515951313, 31008360451097697, 1521320665276306, 3125573426900280, 45099286911778815, 31304814342880444])
  (.w [31005197111132159]))) (.s 4 (.s 5 (.w [1605424415506431, 66347497470423582, 56927030395330585,
  67329974226096037, 37607645367819281, 3728389814453140]) (.s 5 (.s 1 (.w [45981163956731903, 1836826014379781,
  31123328085563559, 2692224855993987, 37479541725828661, 56870685984906692]) (.w [46177907818627071,
  56997381226975210, 37292758165150672, 66881300032653300, 56735014845631174, 3905535267807067, 31101818438143952]))
  (.s 2 (.w [2164704709170067, 37200552568836770, 56624371924921338, 31521349114730301, 1724116234778759,
  37332036270472485, 46268205211058175, 30937581461256791]) (.w [2672305546229588, 37307292536910475,
  36948622186679018, 46250338147106815, 56696207075538306, 30782345065469358])))) (.s 5 (.w [3317638897860607,
  67460007192966214]) (.w [2876597296168959, 31213095100357416])))) (.s 3 (.s 4 (.s 5 (.s 3 (.s 5 (.s 0 (.w
  [1483602680137693, 29679880085270333, 45139006769332223, 3886157388754048]) (.w [45120864827473919,
  1335577963037339, 36122189616655819, 10160275153403655, 29786732075330550, 3919829251223761])) (.s 4 (.s 1 (.w
  [10032849314850113, 56767992029361637, 45164982731538431, 30484031469856510, 1376472852501014, 1439452732289851,
  4187285024489651]) (.w [10072419863625727, 30567181136711597, 4260957929490808])) (.w [10137374355874674,
  64727113197859751, 1364199062437822, 30156927371084238, 45081007530967039, 30645109178878574, 4039264218444043])))
  (.s 5 (.w [36050456772606333, 1344645237496488, 36390742502932479, 3895850082470585]) (.w [36064429589393384,
  30967541046823281, 1300172499845119, 4080153315548942]))) (.s 1 (.w [30550553653469034, 30355800018785011,
  64887197676863487, 1533558813424429, 4173747310970757, 4495559682654495, 56522149048694946]) (.w [45451817827434495,
  65411747469119359, 4355992896110142, 66778838813273159, 30605947222881151]))) (.s 5 (.w [31026707065773711,
  3181369566488124, 67533172454240225, 3959685400575946, 56880417419027641, 45152132189388799]) (.s 4 (.w
  [64857798914172254, 4024007183577186, 45396361209708543, 27942629921559694, 30844809548783852]) (.w
  [28187534639359018, 2353030350182850, 45220989105078271, 31006986044197721])))) (.s 4 (.s 5 (.w [3844236248088575])
  (.s 4 (.w [37160881678712831, 46217028445802176, 4146054917257725, 30478189891416137, 65523277347269393,
  56603006826412107]) (.w [3655950891500208, 37274209223551336, 56783464390696755, 65324872024195071,
  30791620091704512, 30705859718960860, 3818815545489324]))) (.s 5 (.w [67419237685179148, 28586981952255974,
  45410036385579007, 3590326161511857]) (.s 4 (.s 5 (.s 0 (.w [56852389019302395, 31059555886019682,
  28188179601293311, 2690849761982194, 11268605139827, 3745558365389901]) (.w [28202143667080268, 65110477289060443,
  2083886777793, 56927495279615567, 45549674362306559, 31203454358957709])) (.s 0 (.w [28127225425428479,
  3459203657612617, 187901912288697, 45671427946858060, 65141414390346330, 3132239059908000, 30895043710476072]) (.w
  [178461326073961, 3153268805834234, 28247000723374266, 45758100535246847, 65145305161454314, 56685529669054835,
  2868837032549509, 30957237886086552]))) (.s 0 (.w [2676490675359566, 3535686961937048, 28257242675412991,
  222124005899664, 31244136790963162]) (.w [28252180670629058, 3208032861218090, 9094574579732389, 45408548352284375,
  114074331381759, 31301310995053323]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [3910070836579184, 1120127470796799,
  29532479882503703, 66976270427044233, 30726613201093044]) (.w [30654315462918143])) (.s 5 (.w [29898195060391935,
  31120831904776485]) (.w [30890916621320191]))) (.s 4 (.s 5 (.s 5 (.s 3 (.w [3826094742187707, 928331411226623,
  3836541533874438, 37644343786566319, 67223935851121248, 29590547412827026, 67245237927172708]) (.w
  [3952057441804745, 920962187663448, 29393050766105085, 66869825598784924, 46809728053902503, 37684730249871359,
  3665845308464553])) (.s 2 (.w [1306681480129481, 67407210478038017, 54281044633557246, 67124291523755632,
  37629548510052351, 3921066764810110, 4022495244344076]) (.w [67448579294675439, 4247345163215845, 29212938535102875,
  4002912152109513, 37645560148131839, 54247709295121729, 1233821374198337, 31125663286253037]))) (.s 1 (.w
  [30029588378618279, 4024902262947166, 37426207578390527, 46251285164793291, 54104823740267902, 30862401647085242])
  (.w [54266602547314687, 1402159501509507, 29942043719667324, 37489678119056880, 4222468859569526,
  30758427457685684]))) (.s 5 (.w [38037261165527039, 3430515115746133, 9544384327551070, 29041279827763945,
  31428657339758854]) (.w [31067937993392127])))) (.s 3 (.s 4 (.s 5 (.w [20577862040366359, 30050025344926834,
  45331040635964874, 30881298222355338, 682246965035007, 4175880439215145]) (.w [40497084322565584, 20610666562071370,
  30485265550147583])) (.s 5 (.s 0 (.s 5 (.s 2 (.w [36085563674081959, 45073448388526079, 29182641507459675,
  3625576063456916, 29356118964580618, 707744655934424, 31313063015956939, 47582679263419448]) (.s 0 (.s 1 (.w
  [45062109674864639, 31291964218855915, 45182796049288731, 29323365220658722, 55268837490962349, 3836885700096242])
  (.w [31114736230626810, 45093377036779519, 3914262621520278, 45106864675849084, 29132595532294205,
  29114342443770230, 3884712561824485, 667016220264560, 47617653622321820])) (.s 1 (.w [29620431700570330,
  29230263668723704, 31476956819121708, 47309443879877523, 622622306241457, 3926082224672528, 45139144208285695]) (.w
  [45145736402261204, 36036247042891055, 528658934530047, 29157579657616242, 4047303582470353, 29344122611881214,
  31272792233642454])))) (.s 1 (.w [55160436781219839, 4095063363178274, 31010217306447207]) (.s 0 (.w
  [30500592029103150, 47815015857681897, 814189850766090, 29277184589183131, 28950141159342079, 3881345870158159,
  4221712934419708, 45235791055292004, 30887552052052198]) (.w [744705489344075, 29871878005527332, 28996870403522559,
  30922878498678679])))) (.w [29206192251197001, 36102811425585030, 29731552171639801, 606915234221682,
  45094407828930559, 31049591810305729])) (.w [28491919688466431, 30784492275716910]))) (.s 4 (.s 5 (.s 4 (.w
  [37401399847288831, 29407565849287934, 4049099351966037]) (.w [20306262073510671, 29961486033383356,
  30905348284032686, 37617151022072920, 547831668539391, 4131071643996342, 3902169692872092])) (.s 2 (.w
  [4032324344640506, 9068840625373183, 29873804016062476, 37497347863714827, 37240428562017946, 30269010968182944])
  (.w [37092997166383838, 100948911325183, 4348912928579310]))) (.s 5 (.s 4 (.w [3587845560735757, 31118103356470583,
  266772482215250, 3602688244166689, 37835435726185591, 250138895319039, 31089104309580213]) (.s 0 (.w
  [67495858705472082, 29070373469625868, 31212181894508580, 574769703419903, 47443654680593980, 28760502614440028,
  3697043394209117]) (.w [648765790681274, 13537736916991, 29124706113762602, 3441473474716977, 38083238248575134,
  19828049565319980, 67502456416049692]))) (.w [2776885781454794, 265600956557986, 9092411405893631,
  30453244111505776, 28594532948122198, 3956524976525781, 30970700732353696]))))))
theorem root19 : check ⟨true, true, false, false, true⟩ start tree19 = true := by decide +kernel

end Cover

namespace Cover

def tree20 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.w [45450347873633698, 1993622555802637, 57743739887265149,
  3080902540398241, 1356866068152319]) (.s 3 (.w [1291307687346175]) (.w [37917921374635749, 57679418908638243,
  66144010541272436, 1428651591452871, 45421718696624127, 1337995527035773]))) (.w [45578265232379397,
  2321140740111625, 65335955657702910, 37671334233254008, 30585940119372684, 1608791669866495])) (.s 5 (.s 3 (.w
  [66952699139063882, 2384019054696076, 45247239945191423, 31098449557523623, 57934642759702517, 1387308414912826])
  (.s 1 (.w [2723012972756300, 38098358398272320, 1519876152195119, 57826340621762770, 1544759168893679,
  45361726593433599, 45372654888855256]) (.w [2007986365744409, 45287132051286859, 38225782760525482,
  2645291278690333, 45379925527588737, 1467435706220543]))) (.w [64795717747703954, 1196484734450469,
  28057478124856905, 45481304181671339, 65213701134995079, 30880746252257085, 37882712451068991, 1891159999774719])))
  (.s 4 (.s 5 (.s 5 (.s 2 (.s 0 (.w [3074238608567696, 1724999168663914, 57173849588318879, 37862443078394396,
  66695413852411886, 45606451582520913, 57780436203363893, 1255023803629567]) (.w [45520320564896318,
  66149037742853601, 1491831120461823, 57691519033973693, 37796662466935084])) (.s 0 (.w [1452322390964931,
  45670308457621355, 3111894066273504, 54586424645339406, 3428553854395635, 66126280062563848, 37918661797914516,
  1160740681547775]) (.w [66020865151215610, 37893789519596876, 3002424265977945, 66814161233581847,
  45509097879625443, 1116279180099583]))) (.s 4 (.w [4058504017862327, 57166496952729229, 66248807725391044,
  37571978827500006, 45769328992099744, 1409711345762303]) (.s 1 (.s 5 (.w [1508805508585047, 3333445217857766,
  57268272647816150, 57464670927813722, 1186273025004476, 45683127586127871]) (.w [28358886849578689,
  57302565267557234, 1195445674904509, 57182301367698101, 37765750924834873, 1405744513955107, 45729032196587519]))
  (.w [3393780183329853, 1142133250323880, 45548324202760304, 28204923581872805, 1313297919901695,
  37853007775905476])))) (.s 2 (.s 5 (.s 1 (.w [1793036892836267, 37587168928382280, 57149248504756699,
  28113215870600104, 1863129868171997, 57088845315179774, 45870800477093887]) (.w [54765447123632349,
  45536829941345027, 1788801671142909, 27938770451473862, 37569350248431615])) (.w [31325910927117144,
  37411776488275967, 27997669376444295, 45971678204795345, 65253623383109518, 2486483827872484, 1972409042344045]))
  (.s 4 (.w [37501556934062866, 65577487521011128, 28240967750157479, 28490902189902580, 46193179579784449,
  1594796152833227, 45932098250342399]) (.w [1644739411145038, 65291682003499323, 45881039679127551,
  28029953015251217, 1789527587452482, 37644832548966828, 45842150945071931])))) (.s 5 (.s 3 (.s 4 (.s 5 (.w
  [38135148434372555, 28606208211029150, 3244456329765985, 55093917650948423, 45529951872483327, 1044470767065325,
  57803663024836061]) (.s 1 (.w [2823207512840198, 28387473183720215, 3341278542849508, 66490560601006138,
  37895856020790544, 45555446798352383]) (.w [1665625151504813, 45502257923358719, 28324746523059319,
  54741341905233965, 2893574281600765, 2067496648599047, 37924875619116573]))) (.s 5 (.w [2886565756486662,
  28643745719105928, 37990808684961527, 45354923365236735, 38206405846769327, 2511634195144288, 66895593926179448])
  (.w [67069041731016895, 38064503147893250, 45403655728555337, 2534443973205986, 2439691181783933, 28527891542794429,
  45452161424818175]))) (.s 5 (.s 4 (.s 1 (.w [3326442902477416, 38000896127013808, 908704093079105,
  28408936803377134, 28329687000525987, 45509267309985791, 66607867641988851, 57510231142759982]) (.w
  [3321631152563803, 45466304316197668, 965541724092302, 37979124488208383, 3210644574979335, 28422095622917947,
  66432290804077798, 57512499504675107])) (.w [3039946382194696, 57861183281227297, 28559608373051391,
  66836841158635899])) (.s 4 (.s 5 (.s 1 (.w [57245455056910706, 66746128764527980, 3317023048934382,
  45521155779461119, 57399251807153436, 37925747403351720, 28409903402262342, 67015165319958752]) (.w
  [3252221371356604, 936875664351801, 66687442729967408, 45388229876847578, 28331040643260475, 37875701675720703]))
  (.s 1 (.w [37761790168549623, 57417048239136754, 57227862921125862, 3124540293680863, 45613033719857151,
  28314660235871552, 67213764759988144]) (.w [28287133081640709, 3365676694296983, 67298839282757783,
  45550911312887807, 37801896568173634]))) (.w [3120071606524958, 38068343408565859, 28403340282953727,
  2237304153129926, 67082993989377733])))) (.s 5 (.s 3 (.s 1 (.w [28328168972887839, 37801016212863611,
  67031451867772752, 2250505934775052, 45655639795433471]) (.w [67161056680902032, 37769721794594146,
  65310455611699638, 28445037845790625, 45596128728580095, 1978339781032118])) (.s 2 (.w [2318131553428379,
  67469126857288320, 45819879344832511, 3392543489689927, 37685753283275043, 54581635483543887, 28231534722025891])
  (.w [31239187426783256, 45688487705313279, 37751548894008559, 67202631959422680, 2093819665394368,
  28245200901197644]))) (.s 1 (.s 0 (.w [28119732181557638, 45841938296864767, 2313472192739821]) (.w
  [37601888907241521, 65312278573598273, 28179039910887423, 31305709868817800, 27986132261978944, 45821289552288227,
  2291693142929673])) (.w [22246762553403829, 2133555669015253, 65278494177789603, 37455043363289320,
  65126422676102651, 28147497671065599])))))) (.s 3 (.s 4 (.s 5 (.w [36141292038597702, 29293128230296302,
  37565435061928222, 45483222628302847, 1232581948066324]) (.w [1381241225697047, 65119125910847487])) (.s 5 (.w
  [54913737537482429, 45548865875764117, 28743448493593913, 38277299378440381, 28394890660848760, 1016251742891197,
  45297130285301759]) (.w [30927544104059495, 1572343044675735, 1937982367924492, 2275930125205850, 48487225850632001,
  64931865336741887]))) (.s 4 (.s 5 (.s 2 (.s 0 (.s 4 (.w [66229703289869447, 3714632280669529, 1191581930903963,
  45804417462566911, 28912441639436332]) (.w [28376821472571073, 952451947560959, 54684970143943682,
  45732988344157602, 28760003523020942, 3649486188185366, 45585994470560309])) (.s 1 (.w [66176585385208508,
  28647449509757012, 65061609943790662, 746661672240117, 45594548180615167]) (.w [65148058321115922, 883251434487807,
  65897102014135719, 37646460179710936, 45581399722937600, 28551592623870117, 65450637308441204]))) (.s 1 (.w
  [3679519096764357, 28875455319578528, 65226404850098481, 28679470105798473, 65627529182974721, 45539160282365951])
  (.s 4 (.w [66094943065008124, 65335143921869977, 29000649974743039]) (.w [28750052545078065, 45423299851350194,
  798176722288639, 3557197241560074, 65182294663210004, 65071041964583720, 28915853435327075])))) (.w
  [45764285288153087, 28553145678439634, 56956282889179804, 65422885317192739, 37479952543619705, 45684093418231868]))
  (.s 5 (.s 1 (.s 0 (.s 3 (.w [3131550308119377, 45460132884119551, 28554470608755727, 66357657741928027,
  45401676360734769]) (.w [45424706113738855, 45492843355045887, 66328659285688217, 900922106807913, 845284266842238,
  3250502980037973, 28501728218038796])) (.s 0 (.w [28450974779198714, 841543241757003, 57416155147118542,
  66649097220044580, 3328634266890636, 45384129142849535]) (.w [57410244086440695, 66614393613362942,
  3422230012950792, 45370728844886015]))) (.s 5 (.s 0 (.s 0 (.w [1064327255687167, 55001700496654526,
  45314229332205338, 3023867073779961, 28654892229943912]) (.w [66554538619623242, 45417732966973439, 776374484344797,
  28686013475425737])) (.s 1 (.w [28711630234445241, 66534129624216725, 57482331084943462, 45149546869813355,
  628971789174552, 37893438589995439, 45292319921930239]) (.w [66566427130379512, 37937558250290145,
  45192745400139775, 37762592094188188, 655493199553029, 28722351797892796]))) (.w [57414367895217228,
  66642430672527219, 37830560774301875, 28487472651596080, 876532989264249, 45392650357964799, 28555978021184926])))
  (.w [37987371402566213, 66979912253841263, 45348909317449573, 45698880637916328, 65208482403656453,
  28325343676858367]))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [45620125061301389, 37880469409420933, 752421867225232,
  54608233390584455, 1244784601595903]) (.s 5 (.s 3 (.w [30598312655896674, 1383116908265471]) (.s 0 (.w
  [30593430921025234, 54479953945406099, 45806135449485311, 37817781596997302, 1485215623779503]) (.w
  [21265860889267271, 30280827183613096, 45783183144255487, 46052366071315253, 37798890836392317, 1441836640799084])))
  (.s 0 (.s 0 (.w [45909626981449727, 30237603608075538, 28096753548847796, 30122016929715628, 54355055500500688,
  1662421125055156, 1572516105053200]) (.w [65187237029050133, 37829457874620215, 30263650073241631,
  45891347600637951, 1834882745011090, 28241939547718612, 30044020175850713, 1530693227732886])) (.w
  [65278445616475802, 45962443627550360, 1335013274550271, 21259195081655292, 37639609132580541, 45861513615909817,
  30335740964200820])))) (.s 5 (.s 3 (.w [28430416686872822, 38551720892002670, 54786272792948406, 30987743836937200,
  45537212803427071, 1534494795011384, 1228154488225791]) (.w [31147927642538036, 1615170959428060, 28499410890700770,
  38580770521804091, 45460682639933439, 54856055585390511, 38167520722309396])) (.s 5 (.s 4 (.s 0 (.s 0 (.w
  [45768467477851548, 28473255389557819, 30906724264670618, 54572747816173567, 1102398814970421, 28246612545781481,
  1629330434796411]) (.w [38004697275074149, 1780322159287726, 28408235217934373, 28501620828644796,
  54581889099286034, 45641139985842175, 30722693585670796, 1587508861928924])) (.s 2 (.w [37836023049312792,
  22248549909708778, 1610853254168575, 30810107429284098]) (.w [1546815387412360, 45602725798346751,
  64901783158397658, 28295834800386747, 38028691752331812, 1518019025491057, 45590310419950342, 30837043327495297])))
  (.s 1 (.s 1 (.w [64699190246354421, 28320189716103167, 31071100612031465, 21703260394363628, 64804341248425703,
  38210867020917054, 1777934738079041]) (.w [31007809396634669, 28322732336742399, 38293877439375310,
  21744148312678118, 31144217377702661, 64767846716001372, 38103164793857086, 1758405889844934])) (.w
  [54635515022024978, 28350563724820479, 38055547680401353, 28576328996090481, 38530417503835601,
  31009255440004482]))) (.s 4 (.s 0 (.w [30254783198089962, 45794448387798643, 1955914153397834, 37771386504538553,
  65222690916963312, 28266244926865407, 30568900525155689]) (.s 5 (.s 0 (.w [28294753748241395, 30772514225679937,
  2024219620106753, 45706423488741375, 65074078542902570, 73287357612560, 38019270175686570, 30655076337234389]) (.w
  [65038077237355449, 1933514641744752, 38065928458453291, 22050293525419872, 28320624858362328, 51402168598527,
  30868171452831970, 45688822301270414, 30681257650574421])) (.w [65112497612603912, 30761999677634543,
  22054554863954268, 45779258994003737, 28240649096500006, 2099742170202168, 88579405512703, 30580310915629986]))) (.s
  1 (.s 0 (.w [28469068380381063, 27911247183092132, 30654868233804957, 132216273240063, 1963285335146224]) (.w
  [28363895303307263, 30835874722195896, 65002315525206654, 2047913094125653, 38012459831976796, 21907703204271884]))
  (.w [38975284608963054, 215886368869233, 2157040652759186, 38377440694563251, 9153992662564501, 28414816435568639,
  30764133322348681])))))) (.s 4 (.s 5 (.w [54630556531442836, 29289898353126459, 1447168602758722, 28839690528682582,
  834066317268338, 37847251812351999]) (.s 3 (.s 2 (.w [45969069328826367, 54418083040075170, 30127650393730117,
  37908143707316790, 1784652911883445, 2139933303770827, 37631638725209812]) (.s 4 (.w [37708590601976960,
  54117359929033196, 1581527590875424, 65467331487416448, 28918673973382858, 45981644993069055]) (.s 0 (.w
  [54300486528136509, 28146480493127701, 45871831269244927, 1808152650912656, 37814139835442107, 30244610535339639,
  54404749376715782]) (.w [196281863901499, 30583741087864725, 45624944691298556, 45993327304114175,
  65142296330478808, 37712742107548218])))) (.w [28374447899171533, 54320306488505118, 301475078437903,
  46056480503234559, 46184250154762059, 28079200174957788, 37574983173835039]))) (.s 5 (.w [28440355216513602,
  9195015146056879, 45507759094646479, 38034924703318015]) (.s 4 (.s 2 (.w [54383853928432846, 30585737135915288,
  2134302542302110, 37950079696665067, 28075410939969535, 37915317368926750]) (.s 4 (.s 1 (.s 2 (.w
  [28042975346950143, 45863640393909971, 2075950530558663, 65223856456784073, 38169342140223572, 30398199546604421,
  37954012003754718]) (.w [45776408835977335, 65302268663411768, 45895863147839244, 28068951309156351,
  38153417329465134, 54409555215799925, 37925744011658043, 262796410485016])) (.w [28177470102936277,
  38180560736942310, 45861274206720722, 294799782872401, 30401978451333548, 54456199583629311])) (.s 1 (.s 1 (.w
  [1974585557139924, 65101398041530793, 22112485123258764, 28159935896354815, 37935377783370179, 45724378463448879])
  (.w [214805929515831, 38434186211236731, 30366726817101170, 22258788284064959, 28088879957409791, 37968044314584781,
  28318715491402792])) (.w [131373362159790, 54638532577111444, 38296710382997677, 30604840376217509,
  28347402628890623])))) (.s 1 (.w [22086990725200353, 28209855493713893, 37926367956533820, 2251884502694391,
  38124986800555103, 142231336972674, 28347333909413887]) (.w [18309698668156, 38318968433832654, 9381453513294420,
  2097804415786336, 31430021038659219, 30666687956724711, 28391589252431871])))))) (.s 3 (.s 4 (.s 5 (.s 3 (.w
  [64795945457222494, 30125524603602715, 1382796568501442, 45526241020739583, 29560581332404459, 48253236252632383,
  1107180428123305]) (.w [38012798493817139, 1080365824722502, 45637566573051903, 64785219344086112,
  45409221682325062, 29553295384291660, 29236090612630746])) (.s 3 (.w [64877515943224440, 30161737692596572,
  45644301081772031, 64944110821096001, 1363353704883837, 30064642951254020, 1239892709408920]) (.s 4 (.w
  [45822696843378687, 21103545665295393, 46128438060107008, 1392909345711246, 29890984382200809, 29347558228437272,
  65162982565465204]) (.s 5 (.s 0 (.w [54597328337484112, 64974095151403705, 1424989425632460, 54533879649430663,
  29915725583027830, 28802882669805116, 45672476067233791]) (.w [30529452594915334, 1255723969996376,
  45794246980009983, 29568274184273596, 65021296212182486])) (.w [28066632165558878, 30090067627727235,
  54349975652521630, 45754007378449396, 54604221336518655, 1405808419563905, 65130369739140774]))))) (.s 5 (.s 0 (.s 2
  (.s 5 (.w [28856640502525983, 54729912498356511, 38407112572666686, 45422972643489414, 66993587120100604,
  973342668488703]) (.w [48057110794756380, 30911189464889538, 54809708260419215, 28582778398433245, 1214782137407174,
  54931411042695136, 28778423490114968, 45399522305638399])) (.s 5 (.w [45207726246068223, 55022801823785590,
  29116343259936063]) (.s 4 (.w [45458208738770943, 54939580409176203, 45387588301419172, 48108103486781746,
  30178021569078617, 1033285190761433, 28914631978219287]) (.w [45220508068741119, 30945205873860385,
  28786652902029080])))) (.s 3 (.w [1269536952176560, 28670865356861997, 31128617365706073, 64558721054181043,
  38486206372630983, 45285173096349695, 45264560076998536]) (.w [28526831255643331, 28852290656882110,
  38013762689205322, 45517869310162235, 38373920452698300, 891984885760623, 45336781423378431]))) (.s 5 (.s 0 (.s 2
  (.s 4 (.w [1162887412424265, 30439842661505252, 30533989005689598, 54700438159357961, 28326395994305524,
  28414765318268912, 45559776125386751]) (.w [67377110590337510, 54865699208248637, 45477853196376079,
  30679193968849537, 28464019580911615])) (.s 1 (.w [28524110833978014, 64772642309144575]) (.w [30711353219017291,
  30425209504671185, 1126335255673489, 45491490465227747, 54722288825435613, 45576427302860468, 28590463418105855])))
  (.s 4 (.s 0 (.w [45568915815792639, 28496774914904522, 881550997151920, 38033971386915987, 45633411509774488,
  30769354846449854, 64857398699510324]) (.w [30673489864025701, 45539503879749631, 28198085032044227,
  38175267887466973, 14999462111736, 31094189451760712, 64862290479254691])) (.s 1 (.w [67425901446773244,
  21490848718815306, 38289264009279250, 28447114589634559, 30946855800763248, 64780097291291674]) (.w
  [30981492349634144, 45562467954872718, 21662372365181551, 38295936184276625, 28567236234969087, 28323565587551820,
  64743811150737618, 9091486532838630])))) (.s 4 (.w [28180757897805823, 30468912246723787, 65101194042010293,
  30623874402556977, 45711094036915928, 150669633283744, 64973176705227397]) (.w [47117531089809, 38896947757612686,
  30737741084111398, 28301772896337919, 64938006908069107, 30807630247795605, 38777782989714183,
  28350571892919541]))))) (.s 4 (.s 5 (.w [37971138593820466, 37695083298412447, 725203923439699, 45597854330341029,
  54543823033825729, 28441715893377173, 1213311100066350, 29014118992183295]) (.s 5 (.s 3 (.w [37773523371822111,
  45877191388430335, 45612010682621912, 9348327263632870, 65141879934308472, 29829682391070600, 30104052827017,
  28788882630939109]) (.w [66874633665801863, 37668823150485251, 499054507059328, 45953454024461893,
  54180314179848270, 37233126198658795, 9149091162643854, 28604894508220415])) (.s 3 (.s 0 (.w [28421601126702249,
  45964396404408319, 30253408325299038, 29760552045425445, 29108615208592235, 54281809005601407, 65269775406994356])
  (.w [45642894865323, 29222962843950325, 45892790709649407, 28460258404071870, 65286409076009856])) (.w
  [28473913109863974, 65522791456537353, 46096681397125119, 29336005149346007, 17795138226599, 37410767716664147,
  65241378305741120, 272567257526768])))) (.s 5 (.w [29456200632426498, 38220335659743015, 64900187167433449,
  37883866953897609, 686310806592060, 28719381156462591]) (.s 5 (.w [64940252361158310, 37857090424942543,
  45783183144255487, 28734101141987545, 54971921976439, 45609178379674859, 28482273167449512]) (.w [28191787660102378,
  65140018878763548, 45749083935490157, 48567078020802262, 28592595367903159, 121083718008831])))))))
theorem root20 : check ⟨false, false, true, false, true⟩ start tree20 = true := by decide +kernel

def tree21 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 4 (.s 0 (.s 5 (.w [66347486595877038, 29662840989333819,
  45748548527980543, 29690253914269045, 18068532131252608, 1343714219100644]) (.w [10057547087103107,
  45708538801500362, 54622211485606362, 1467504425697279])) (.s 1 (.w [45752602977107967, 37737579081448798,
  66350650734427420, 10228859650196428, 1392936431413523]) (.s 1 (.w [10179245133688230, 29834561688307989,
  66484719823278040, 18066514416103055, 45723672077402111, 1324843873809248, 1351800522989180]) (.w
  [45791085884080127, 10135693044850634, 29843014268837587, 30039276499823323, 1206171354068444, 1279033748597436]))))
  (.s 3 (.w [27089327465002330, 45448862889934847, 30337589535636530, 1269748156045154, 29989113556986425,
  45525838112207810]) (.s 1 (.s 4 (.s 5 (.w [66335874684879971, 38004832115113248, 27069025413376807,
  27024140384862207, 45561486760890565, 3195731370097307, 57627122576089246]) (.w [1459748421558150,
  45636260902993919])) (.s 0 (.w [3042350112004800, 27127665961082358, 57666773814807518, 45562731062886399]) (.w
  [27089510534906554, 57705394401881678, 45530707786727423]))) (.s 0 (.s 4 (.s 1 (.s 0 (.w [3217722044597949,
  27039781677297847, 29719320639850015, 45664435888455679]) (.w [3262388813786692, 29720353573510352,
  27035509658484495, 45833832762124317, 66253616304079918, 45644644679155711])) (.w [18120526202944765,
  29867622970534228, 3227961205536498, 27050819067364900, 45905386587480382, 54710745565137929, 45690068253278207]))
  (.s 0 (.w [3148795884199699, 45695007739685546, 29975092996935157, 27089418628778285, 54792925019635711]) (.w
  [3201298170858534, 27095131369000694, 30073501449675705, 45604100187881471]))) (.s 4 (.s 0 (.w [10217287861480100,
  29831403551008016, 27065590980101095, 66427614304779090, 45643064131190783]) (.w [66195479542210716,
  29671216382587384, 10221700848467905, 45627533529448447])) (.w [37988817249292266, 29894760879141880,
  10262367681130808, 45580529407361023])))))) (.w [30417716010446043, 65507873485762164, 27777858175101770,
  31514889553182731, 1572946459855527, 45802630756171775])) (.s 5 (.s 1 (.s 3 (.w [55036884704806907,
  27213633873690280, 67439233093314756, 1973697942253746, 45352930500411391]) (.w [27197525880389269,
  57812665028454115, 2577808104293695, 45214548365485412, 2927038746385414, 45427972169007103])) (.s 0 (.w
  [27190804368174178, 54789785386339324, 3189755540244267, 67553995163948921, 54970383385220047, 45451955266387967])
  (.w [67425145664950549, 54824204085536477, 37991220112314873, 45423161805635583]))) (.w [2157112374085956,
  30784264799970843, 45632687490203647]))) (.s 4 (.s 5 (.s 5 (.s 1 (.s 0 (.s 4 (.w [18112736080691199,
  1532554806072333, 66623739744476431, 45758477673847149, 3584753694745303, 66290248704333225]) (.s 0 (.w
  [1394249463496703, 66201046707400809, 45877713355548632, 45415784028652175, 3372829909262818]) (.w
  [3218892994928881, 1378187653191311, 45667068339332207, 57499100279829791, 27030226753800916, 45718586836123647,
  66411329917489232]))) (.w [57604446587011635, 45612002927706111, 1530664050674481, 66301518063405358])) (.s 1 (.s 5
  (.s 0 (.s 4 (.s 0 (.w [3493975238777070, 66660230509153769, 18084148778369023, 45789836390496777, 29708669094628831,
  66323092404177822]) (.w [3461677419343090, 66683046478102330, 18091087011005871, 45761880106467327,
  29696164691916899, 66329276452058727])) (.s 0 (.w [45838914639888383, 46660456392167483, 66037493734042699,
  3398182608802675]) (.w [27024560348648382, 3265757815738580, 45790536128266239, 3391993813130322, 29771409015538033,
  66452972729755645]))) (.w [3081863514740553, 45559569966956543, 66346597695644404])) (.s 0 (.s 4 (.w
  [18107717447188876, 3497409485274462, 3460439278846658, 45840357748899839, 66592198993010020]) (.s 0 (.w
  [31477299964249807, 45687447171374842, 18085866765287423, 3515143477431372, 66566015081172819, 54701295237419657])
  (.w [3515140110096872, 66619066644938548, 45762223703851007]))) (.w [45585958246023167, 66443766669315041]))) (.s 5
  (.s 0 (.s 4 (.s 0 (.w [18120760912693934, 3448280587980974, 66562993786696268, 66687650699551077, 45865165480001535,
  54685505752240544, 29546308607535217]) (.w [54674391553586891, 29685317351216441, 45891622478544895,
  3460166359643698, 18084239507050903, 66655697121928162, 66386587955631700])) (.s 0 (.w [29699940983669611,
  3492807598962839, 54725373774004223]) (.s 0 (.w [29693003517190641, 29818483494889723, 45790123811405823,
  3455630504932232, 54724982049663177, 66791622438364276]) (.w [29839722954707905, 45721404334669823,
  3232290990181088, 54724901717320117, 66812308289921784])))) (.w [45649936078864383, 29747502774926482,
  57479445002938401, 38091222883888824, 66955518690876326, 66417928163342801])) (.s 0 (.s 0 (.s 4 (.s 3 (.w
  [3496310249361471, 29607311602278374, 66619962425057166, 18126186382924167, 45905899331847522, 54662770330697727])
  (.w [54537975760945151, 66555986648229548])) (.w [3565236861937053, 54690189401915391])) (.s 4 (.s 3 (.w
  [54647872992428258, 45896226683486207, 29666203107503322, 18115969535604612, 3308911653934379, 66433250869269542])
  (.w [66556943522594815])) (.s 0 (.w [45816580809949183, 3449926207282217, 66745924236075658, 45869156185611118,
  29680566649347157, 54692355769286597]) (.w [54755564855950357, 66834916297437497, 29705166031460438,
  45804761059950591])))) (.w [29745917521090635, 45795140333207551, 38123170631363064, 66988228416755863,
  66534955734171473]))))) (.s 1 (.s 0 (.s 0 (.w [3517133718323151, 57197352346128642, 3395087149371230,
  66901984506309834, 1586477149537517, 1473233085970565, 45806891363729407]) (.w [3587362906716664, 57290742486509777,
  66868105905772201, 3215318061256549, 66599413072428338, 1536460971211407, 45784832411697151])) (.w
  [66545881775578594, 57386880234472862, 1482903488973123, 45757344621002751])) (.s 0 (.s 4 (.s 0 (.w
  [54560034712977407, 54616674873012833, 3600008746240331, 1410465571960380, 66894289428354261, 45942384310124589])
  (.w [66680915155776633, 54601486775757113, 1562205450278346, 45915330698018815])) (.w [3715525734818308,
  54600177434393833, 66976888573684207, 45804829779427327])) (.w [66754581972260373, 45814313067216895])))) (.s 4 (.w
  [37426915099226700, 1696559572724036, 54288674374830515, 45982469626789887]) (.w [3209750039287024,
  2062891112556412, 37589360439488295, 57163747108087299, 3093683620165733, 37621926657242595, 45896639000346623])))
  (.s 5 (.s 0 (.w [67257195192573247, 2905944841551588, 45603825309974527, 54768950898789412, 3090935471617771,
  67104088556230543]) (.w [57770747206293469, 66188126183505958, 38228720263239650, 45605199699509247,
  67054336447848350])) (.w [28102151339809618, 2748643864159221, 67553238968094587, 2431298713849705,
  45788818141347839])))) (.s 3 (.s 4 (.s 5 (.w [54815671268089902, 29530828465476395, 1205231037807247,
  40488897249106583, 45653524551731907, 45501845606498303]) (.w [39897772449070999, 56166427678444958,
  40463608523888001, 1461458982882071, 65305839165225297, 45700444894265343])) (.s 5 (.w [45363307141398527]) (.w
  [2434804561127427, 30859237631210766, 55663402872054435, 36131189924210126, 9189719024162814, 64946984560910516,
  45537236137017343]))) (.s 4 (.s 5 (.w [3699033612729735, 1412532120353436, 66088898237469068, 45961790442712826,
  29334146890387716, 45655090039619583]) (.w [65532684157100482, 4088534522255589, 45829706230005759])) (.s 5 (.w
  [66832303336513001, 28485191839426362, 55040249679783666, 3457346983210753, 45460407762026495]) (.w
  [9101449968877232, 28257201458059494, 3353304458849863, 65303500704672186, 45673163262001151]))))) (.s 2 (.s 3 (.s 4
  (.s 5 (.s 4 (.s 3 (.w [29741173693877864, 10272474758007399, 45621038277976483, 30669640612324583,
  1269661052174335]) (.s 1 (.s 0 (.w [1641112642916736, 45657484165714440, 46076364003621123, 29770122669631652,
  54685241599590399]) (.w [9969842826465480, 37983321089012737, 9839477576592834, 45768889493094399,
  29714858499163505, 10101287885317790, 1314970392964100])) (.w [9850744033077570, 30079753254024209,
  29563064475579452, 1462300083123489, 45749098283794431, 37773047438762424, 1291462671478011]))) (.s 3 (.w
  [38349935933517823, 10242711210196070, 30976335431578981, 30067390585936687, 54942412695235564, 45563280818700287,
  1192538868978727]) (.w [38226105862670615, 29830654010961811, 38009642073251934, 30196714798901927,
  45609888548238579, 1189057682562154, 45719823786704895, 10128362309767075, 54715098984544022]))) (.s 4 (.w
  [29742067490995169, 45871227376343084, 1433407977325743, 45942612330283007, 37698203376231300, 30091300908123569])
  (.w [54545775699447262, 37806027998316553, 45720236103565311, 30014405639515244, 1197117706421109,
  30596180343692596]))) (.s 5 (.w [45560339778321997, 37934324779185494, 914396145245688, 38477831037548508,
  31203316445149327, 54870578028347391]) (.s 4 (.w [28460997473318859, 107296366402168, 54638443635933183,
  38239092999246734, 30806669628962885]) (.s 0 (.w [2160138238935924, 45747703549208040, 38785486117601759,
  54773924804340652, 28439143130333183, 30970703635019799]) (.w [47416438947839, 38120553656486522, 28651375093763326,
  31028635586420589]))))) (.s 4 (.s 5 (.s 5 (.s 1 (.s 0 (.w [29596523098656381, 66738364766501935, 66889546193662278,
  38066881682428979, 29383006514324051, 3424773023632643, 54637206685351935]) (.w [54604977250762751,
  37907807084017666, 67196859779500424, 29619548051869811, 54797359878087229, 45689314590869153, 66573096999165799]))
  (.w [837434378295134, 66639273119628929, 54665142383753068, 3745074650507049, 54534402348154879, 29347497940871868,
  37985272059651445])) (.s 1 (.s 2 (.w [67118931624158125, 54390301305187808, 1516226773587915, 66929609975083298,
  29503676954218861, 9871164187650045, 54517497356877823]) (.w [54397553761012393, 29404244561647320,
  37906285690499898, 66677961808737290, 54675335714374343, 45876779071569919])) (.s 3 (.w [45890986934250454,
  29119824844614530, 37875249603454434, 9908066685553565, 66514131678412364, 54537563444084735]) (.w
  [67152673032239324, 561168750967708, 28798147096060272, 66484171263385882, 37566198160567366, 37888834401587050,
  54467057260953599])))) (.w [37726601777495520, 1579861405002409, 54199414773383580, 54453264790032549,
  28936672422594119, 46007277357891583])) (.s 5 (.w [579240838460018, 38171887313175931, 37842035047302135,
  67061208061074580, 29351531835837633, 54737811999293439]) (.s 5 (.w [54671910021103615, 38297158524071693,
  30722210948152752, 45645952793470773, 38805338943626797, 9050544336247726, 31267499876618018]) (.s 0 (.w
  [38218899958252, 2132990526617540, 30490972100653812, 2322790568126087, 45963705362362691, 28374615541678079,
  30719463599724363]) (.w [9042589785260031, 45984789020951581, 31029939264900337])))))) (.s 3 (.s 4 (.s 5 (.s 3 (.w
  [30399435556896818, 29845149851108760, 55012415155470753, 40193197454797020, 1197543961292101, 45512290966962175])
  (.w [38212703754176871, 29411394936059213, 1223773425428621, 36186234661674487, 45597365679161343])) (.s 3 (.w
  [1282328036746768, 29613496781192255, 39754836307117357, 20836845176551859, 45766420933335169, 1448209720053392,
  45571389716955135, 30361162875413582]) (.w [28995772458527261, 45613480190427975, 1305133409029025,
  20892301623280512, 29815465189600579, 45788749421871103]))) (.s 5 (.s 4 (.s 3 (.s 0 (.w [949772282845460,
  30470357763317673, 45520057932029992, 45087621110151075, 54976680900427775]) (.w [916589474739750,
  38209816843447330, 45373546343432191])) (.w [1061647212500973, 54926601359004411, 29248799046039885,
  45461369834700799])) (.s 0 (.w [31252106363534111, 45323939277886794, 30998119539427012, 45243803971354623,
  28797808733209932, 55027794984339933]) (.w [31342678510615566, 28587579341753056, 38445595203502689,
  45331077706809343]))) (.s 5 (.s 0 (.w [54836664978950493, 30836285562932361, 30657067880083562, 28483124787769820,
  28616835292715189, 45564586488758271]) (.w [31454828661710521, 9177502401682381, 30786463965533857,
  38569837599932393, 45535518150098943])) (.s 1 (.w [2334543980434376, 28470562449148102, 9114659051577302,
  30685105096943006, 30531514166151722, 39341970616708195, 45749716759085055]) (.w [9021527353104453,
  45709378426241023, 28342178423560890, 131349692160254, 30853121318860753, 38720198578170538, 30529869751674318])))))
  (.s 4 (.s 5 (.s 5 (.s 3 (.s 0 (.w [45670002166071295, 66245028801023711, 38087634777115611, 54737115968978092,
  29285590628379085]) (.w [66366729963069935, 38061052066497874, 45540465952423935, 29260289470361374,
  3608460034451485])) (.s 1 (.s 4 (.w [66555440576448734, 3907047575948458, 29192514753789951]) (.s 1 (.w
  [66131093761356017, 45650417115201535, 38152652132304360, 3765143746792413]) (.w [45694790059202282,
  54706005601946751, 673824765149611, 66681398939901841, 3740266059966990, 37990875518730239, 29177983539034155,
  3792768615024968]))) (.w [66825432164064804, 38013552946053119, 645584353014033, 66637348017016124,
  29074856180420601, 3847057681346346, 54677828418325722]))) (.s 4 (.s 3 (.w [66388855958369546, 45838296164597759,
  29149518848661069]) (.s 5 (.w [45884678923915260, 66534750992601216, 54486180945274992, 4109632442759025,
  37764994598699007, 4191407763004551, 29069958140497518]) (.w [37653090629691933, 66578110452402152,
  37714492421704454, 28859506262408829, 4301702787137788, 45876572913139711, 28915459959045523]))) (.s 3 (.w
  [54874497974370587, 38007512896453183, 127203257087473, 29136934294481814, 45691373923336191]) (.s 5 (.s 1 (.w
  [37889268021235636, 705565136987903, 66877451450509707, 29095010764576743, 45775898879721471, 37814007190548367,
  3923540933172266]) (.w [66941017400393280, 670384891476477, 37826704688807935, 54662292577623992, 3889181890561240,
  45728731167055999, 45809606818854179, 28974218231869492])) (.w [37758578741530141, 187747844462779,
  45707937464675714, 3976660151320856, 28742824615197214, 28673070712849041, 45768614615187455]))))) (.s 2 (.s 5 (.s 1
  (.w [4409935035305961, 45872106147151871]) (.w [28817593413022581, 28639743635464799, 9076619070381118,
  37602345715019386, 37688582994142590, 45883238702383103])) (.w [130370685846727, 28297994931678322,
  45976491032313855])) (.s 1 (.w [4316683104782269, 30749448806042, 29581881483073592, 9445159720841700,
  45869357368082431]) (.w [28898488194124512, 29752236926292238, 4102690313403233, 9127165329919183, 194232108098574,
  45880558642790399])))) (.s 5 (.s 5 (.s 3 (.s 4 (.w [45392123127483727, 38224685594427463, 29076875679504590,
  66838281576574278, 45478274825977855, 38081593665841749, 3539537447912823, 28893520856327437]) (.w
  [29191281696356388, 38192929194590961, 3449650765225059, 45271704078909439, 66742487239305189, 28862958313597702,
  54982261728981322])) (.s 1 (.s 4 (.s 1 (.w [66211426098194713, 9035597988899774, 67019842877404065,
  45772875222745087, 3576654104256904]) (.w [45512909442252799, 66955589355818021, 3616578290572607,
  29059493557441465, 38086374557582957, 311997530535493, 38103407752271674, 29033261035982723, 349674454702564])) (.w
  [28878054428246015, 38253551491270754, 9163732299409524, 3382381022719677, 66927965046993567])) (.w
  [38094367050694655, 245281451456892, 66947273655906868, 419201653652207, 3815305353185427, 3707558529801133,
  29038921965910122]))) (.s 2 (.s 0 (.w [28866330003639131, 28570543799168499, 3739370487809825, 616654817060246,
  67123811195097011, 45715357020717055, 54783827407383569]) (.w [330642410799704, 408844079608325, 37995427113136003,
  67093987199807555, 28822827451371295, 45532013456785407, 45565806797646475])) (.s 0 (.w [66647034947135909,
  55118658052411874, 3481742497211643, 45616950730031103, 28771042362019082]) (.w [29052057670982068,
  3788711250694161, 149602300854271, 45425908736002716, 37922501015757633])))) (.w [34616838874407, 28480102828905221,
  45759062607921151, 30187023089743674, 54620307035875595, 28524787346354003]))))))
theorem root21 : check ⟨true, false, true, false, true⟩ start tree21 = true := by decide +kernel

def tree22 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 4 (.s 0 (.w [29563615248228410, 1429571274539007]) (.w
  [10169795362160639, 57342903829535410, 57526586907643449, 29595558848534841, 1391562879943185])) (.s 1 (.s 3 (.w
  [45140656036773887, 18094422064427746, 57484874040541112, 3201297384048034, 57780847870048946, 29696848357281308,
  1328646904289259]) (.s 0 (.w [3280396968100773, 27264342789310981, 45236929006042055, 29624352399767156,
  1459807844302847, 57503432297221980]) (.w [10243155473990660, 1391747048309351, 29672451719350310,
  10062812673462015, 45293075836174335, 57556209323740893]))) (.w [36073617156745176, 3251669451485412,
  57308334211788505, 57652277290179505, 64525888271112467, 29817453314796484, 1322162732400639]))) (.s 1 (.s 4 (.w
  [10044268299605713, 57061776739562586, 57175438362191506, 45397439551881740, 1470665521627135, 1563534627867129])
  (.s 0 (.w [57422614444472521, 56976490328238968, 64816971679952891, 3270707036202249, 45435393872494591,
  45158892771156856, 1588378050990223]) (.w [57167118398706917, 10077095236884668, 65824875063378144,
  45370041650118655, 57461714625637197, 1540716677032423]))) (.w [64677506161889843, 64938674504215142,
  29213275772403407, 37845054055566627, 1811935700379239, 57516007678506578, 1488257707671551]))) (.w
  [64786504481548040, 65157629441197045, 37654357958729594, 2484213721551876, 30389333529486938, 1790004930019327]))
  (.s 5 (.s 1 (.s 5 (.s 0 (.w [57622106427453424, 64524500465715400, 1298910743189617, 45129258815735913,
  3270085499818951, 45291289129779199, 2704394828352104]) (.w [1359347326723041, 37584537517346670, 57704638980876278,
  45171373642874879])) (.w [57412101255196406, 45319945151578111, 64603048589182050, 1662740642092982,
  45283279644124407, 30910158112195210, 3136220552854184, 1723032456211163])) (.s 5 (.s 2 (.w [64273292706513489,
  2908210600462589, 57541636427854225, 1380230690242559, 1681584752248580, 45046739180880425, 57935057202077959]) (.s
  2 (.w [1301295288878968, 64341083995242495, 2831934746653214, 45041016112533718, 1463560931314226,
  57684298900881918, 57849225897225390]) (.w [29448015970229136, 64409322435641343, 1319718589707158,
  1537884381073411, 2875021959214765, 64541127817423344, 57782087551390781]))) (.s 0 (.w [1625696661143551,
  64540693449176491, 57526038229773537, 37933702703540367, 2957825199822161, 57648014235391201, 29112396523582637,
  1819487703387167]) (.w [1416608493105994, 2174839989464970, 67344812340680700, 1754024762068636, 57660179899997491,
  38228239483116829, 64568957780099071])))) (.w [45575524107999737, 30442110812863375, 64866650553319423,
  31249632395049341, 1709503043963516, 37768575704852738, 2085875799618345]))) (.s 4 (.s 5 (.s 5 (.s 0 (.w
  [3053485662192954, 1385728248381439, 18155306255628618, 29384454352175744, 57427432192681882]) (.w
  [29579134819890617, 66147929232067498, 9940725032916965, 1404900982390783, 57470595394265657])) (.w
  [1621092456202239, 37499554206522916, 37740875976040930, 45615736292888398, 1872681849329003, 57293784314112364]))
  (.s 0 (.w [1989399820534404, 30096588594359812, 57204847988984335, 30715201263698730, 2557271545675318,
  37436171902517247]) (.w [57188491318868190, 65198438293972038, 45689069526933222, 37498028548052026,
  2073818005856415, 2208469665477820, 37424970627809279]))) (.s 5 (.s 1 (.w [2115761396748542, 45497516279463935,
  2458388616893582, 64817248570725944, 2871653575904783, 31359447309038426, 57565975597587676]) (.w [2359865835998943,
  28694392843102692, 57830189248147598, 64455799918029809, 37707270238240767, 57637300113012793])) (.s 1 (.w
  [37543373627206795, 37795798962238601, 57195987749997779, 31107661358299216, 45545993832231876, 64789366773238604,
  2398722054946815]) (.w [37530729902505983, 2315737270307963]))))) (.s 3 (.s 4 (.s 5 (.s 4 (.s 3 (.w
  [64915531480575757, 10237216228621064, 29798354630509869, 45087055294516823, 1337624614666239]) (.s 0 (.w
  [29808724335485494, 1640461798271516, 45489682259116031, 57156053125511880, 29306623637535185]) (.w
  [9874095453765631, 57070915828359904, 29593893014150342, 64915089419614536, 1662088039345916, 65196749010608660])))
  (.s 3 (.w [30326113154740836, 29832585757489699, 1441371441315874, 3762599590459128, 45222431501981360,
  64693340032991231]) (.s 1 (.w [3588673036755675, 57142448214079717, 29886450754034889, 1685346456662911,
  64837242085608419, 64923687719010303, 29768876592949793]) (.w [57107604365862014, 64763914935599103,
  2843890506531951, 1734483212737796, 29369977601361771])))) (.w [64687251852939237, 1520232266065658,
  1820790527396571, 2227280176757803, 57227724800337599, 64994949816385535])) (.s 5 (.s 1 (.w [3220541082317010,
  2435423372595873, 64653036715207777, 45220851666124799]) (.w [57472572843774311, 2667832863132798,
  45258738878585324, 29125101826984846, 57597023506366889, 29411327503344802, 64573905582424063])) (.w
  [2378530357998382, 1765151086383766, 28734020224255615, 30400259997335818, 64808376437047295]))) (.s 4 (.s 5 (.s 4
  (.w [65384354734304053, 29357922534293503, 57009584457549101, 3592518189859276, 65015939106427271,
  29132273244519203]) (.s 1 (.w [45657976257642495, 65394703567066055, 28773679294362210, 65025791981686952,
  3336888903107115, 29363788642866104, 57215442652333846]) (.w [382356984052071, 3240125294112272, 65130555745579642,
  64873829017911434, 28978247425327103, 57563560188637801, 57279412423114930]))) (.s 5 (.s 1 (.w [65073771056201727,
  1824538938923082, 4427527426699714, 65871192215248386, 3496999985923489, 56925793767437668]) (.s 1 (.w
  [65047245338181631, 1888499649276666, 2242535634624386, 28635658768716053, 37235933028428515, 56972456194483860])
  (.w [57100872666130801, 64967032723364914, 2159056149750409, 37476151298701628, 28520733471214005,
  28691549768384511, 37419504207349700]))) (.s 1 (.w [2133218729298564, 3018994640366759, 37378688896234330,
  28233148102760591, 56696205253307263, 65260825471877119]) (.s 3 (.w [29631703918479663, 2121541308503185,
  2836881806399279, 37304848982474751, 28430062752710413, 65178613979886485]) (.w [28628496440214092,
  65208411144812882, 2679654889562334, 28066430405710907, 37242932733935615]))))) (.s 5 (.s 1 (.s 3 (.s 0 (.w
  [57269783256916231, 45312386009137151, 2222530974487667, 28552469446401691, 3145911602892565]) (.w
  [2574782608606760, 64639261359395079, 57549538580127023, 28661522553662997, 57470444616729411, 9309389871065780,
  45272322554200063])) (.s 2 (.w [57316310614575391, 28614341407477412, 45324068320182271, 2795788028431980,
  67309971868490634, 3235176480323687]) (.w [65044018806865533, 45381088625234353, 57702507979918365,
  28571703000956927, 64693986422147820, 3345960338278290]))) (.s 2 (.w [28694339648269868, 28872629275676853,
  3057262407881796, 2771804276487489, 64432241050701388, 64566002842599423, 57501442577963989]) (.w
  [45255273625947402, 64899384400948767, 57438291159252975, 45197761921941503, 596776074743817, 28871067551070159,
  28754493891588820]))) (.s 4 (.s 5 (.s 1 (.w [3126674726936881, 45432166861061922, 31452149199993345,
  2741911530477920, 57174470706901344, 28362004951208177, 57424950524241200, 64936332102729727]) (.w
  [28413098448650239, 57332595623074902, 2424918152647284, 46094001716181965, 37549252341014904, 3261496041524819,
  64873931687037910])) (.s 1 (.w [65133350842531839, 28304675004928661, 2660990317269054]) (.w [2613351694758306,
  37385388209209343, 28256095844832556, 28539911001761022, 98996528076910, 65021527512939687]))) (.s 5 (.s 1 (.w
  [64707932243132602, 28450756721901567, 45319204056114629, 67511183716447561, 64843754970819751, 2714231496469230,
  2526952809480855]) (.w [67244344785770104, 37274367038134599, 28377876792668759, 64680626929795071,
  9140671062378224, 57346611529519910, 2444915983671963, 28537575008709747])) (.w [64921425674708194, 68650757259263,
  2481336238219896]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [29866955877786243, 64621757001372183, 37818181588076776,
  1499288642860665, 1623497637887999, 29713894707528492]) (.w [1621088594672786, 48312541438135216, 37731322055098367,
  2177944327227500, 64745722129152750, 29178927186577794, 30271699964740576])) (.s 5 (.s 3 (.s 1 (.s 2 (.w
  [64046642522315273, 1817641166356864, 30965821433764442, 38198982538903344, 1394112024543231]) (.w
  [1758577682634856, 64245976239439871, 1366973609353422, 38145374462686496, 30433659129897890, 29887279092314970,
  64402749750790670])) (.w [1833162518879676, 29344759992015248, 64351079684270491, 38251116177129471,
  47828022556543185, 30775268911247280])) (.s 1 (.s 5 (.w [2687003406284658, 58265938839021211, 29035979518902850,
  29409206519032726, 64293804995248127, 1470650757653778, 38089186120991936]) (.s 0 (.w [29236924948185761,
  30775055820209204, 29016960046579057, 30314363868337561, 1775092803567615, 64477412018075345, 47975128994353720,
  37970452227528845]) (.w [64501062937083903, 30675826976151770, 1780302004764519, 38247273432409470,
  29140599277950942, 37942138299951312]))) (.s 0 (.w [28962338864701682, 30792722493163152, 47800730248068670,
  29393024963154571, 38330498245029709, 1828419117514751, 38082683991074644]) (.w [30852507601969698,
  29108311761123317, 38283984466862542, 64462511310635007, 38053670877675615])))) (.s 4 (.s 0 (.w [48117796657442280,
  30383286863288464, 2057516579546132, 28955519388972219, 64639688154723077, 37786709953347583, 30540866982595132])
  (.w [37893533697194525, 1924546334948701, 64617748608581631, 30597839742639697])) (.w [2163701444509695,
  64618285336894004, 37945080287766108, 28863322822163617, 9411227645820225, 31042719665843974, 30717819730800393]))))
  (.s 4 (.s 5 (.w [29443831787847700, 37727198886494207]) (.w [1829595223440618, 30176995602421672, 37713050453993961,
  64778346468971648, 37514305947566079])) (.s 5 (.w [28946890275767027, 67209022669927910, 28589387277636600,
  29359847891926045, 45571185666361590, 57815757383642246, 37910130133565439]) (.s 4 (.s 1 (.w [37829263371504491,
  2406510156869691, 28606652823176494, 30219665140466671, 30522240845852607, 37630922899587071]) (.w
  [37917243437567789, 30340066508760235, 37558432544647725, 28421207346905087, 28946718305065129, 30711357244868610]))
  (.s 0 (.w [37816884920135721, 30807219742886375, 31167307159924955, 37432396951529091, 28561326359969791,
  64621199709598863, 2269414123365201]) (.w [28596945698715058, 9367941441144073, 2261314945471070, 30877794110026131,
  9156018255682983, 37673047938826239])))))) (.s 3 (.s 4 (.s 5 (.w [30675207704235556, 64744192445775871,
  48171599129219660, 29474033357613697]) (.w [64896406086746111, 1322994959208908, 29213099241800513,
  48247397465476352, 29994284503265716])) (.s 5 (.w [64550197362950143, 30675346885204589, 64514711731796761,
  29163632654751615, 37897283812075098, 29235759321460223]) (.s 0 (.s 1 (.w [28658627421134219, 30400745340947772,
  2083524446449751, 30115836024395283, 28843361199042633, 9101003470032249, 64727905929789439]) (.w
  [28709897868673023, 30407827572016488])) (.s 1 (.w [2115462221819643, 9112932722006897, 30783645772737086,
  28895268257535475, 2317023241925099, 30494685008732245, 64753125977751551]) (.w [9255070407327743,
  64448573272205654, 64933124105411225, 28708971117025749, 30481492053927110]))))) (.s 4 (.s 5 (.w [445729184632570,
  28821588767249570, 37530729902505983, 9058267221390660, 64904038574852469, 29203417413942098]) (.s 5 (.s 1 (.s 1 (.w
  [2137254609630510, 37540129296307061, 64983358726901247, 28622624133218303, 30080717148642837, 29821780152990768,
  37452603921800551]) (.w [99235583311479, 64921918569092267, 30254924178274502, 37423087799722654, 37639730648595204,
  28659457772748799, 29068483396509816])) (.w [127248998893544, 30328043507735572, 37476051961699656,
  28741165230587903, 37748176286605094, 9198359278610069, 3836470987342569, 29244414737583889])) (.s 2 (.s 0 (.w
  [28487452922478591, 2357559432093472, 37370104107485360, 29979147671695199, 30036949611449659, 2301418328421558,
  65011378000675657]) (.w [9408667086479453, 64863635946288769, 30129098644677400, 37367177547874303])) (.s 0 (.w
  [28300192348372991, 64954492454594117, 82518336467381, 37313201670515147, 29947958706088008, 28647891647424744,
  29560520410618221]) (.w [65013374185836739, 29335737235576724, 37246996505318342, 34840774705151]))))) (.s 5 (.w
  [37923624798373848, 37637281370874361, 30774299671880309, 38219583957895670, 1867657948270316, 28913101361381375])
  (.s 5 (.s 1 (.s 0 (.w [30397167833905868, 30339309367203153, 2220470739231347, 28630733031473151, 37569947028767094,
  64829222430563680, 28579757962891741]) (.w [28610320732715041, 28686633551953913, 37581857193197567,
  2214012463309067, 64789940284358855, 30531312149521292, 9109973091642310])) (.w [3827400099315012,
  30278699870051283, 28959634440766352, 29457023570936320, 37591433735817630, 37944080820757336, 28633178588598043,
  9127939375366143])) (.s 0 (.w [64997366868250517, 2420235777451334, 30486091602132597, 30350923467192419,
  37422852621074929, 28426155149230079, 11903146154622]) (.w [37413234773748288, 30302266782116406, 2203289590936325,
  65007123171830325, 9019019004739583]))))))))
theorem root22 : check ⟨false, true, true, false, true⟩ start tree22 = true := by decide +kernel

def tree24 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [1364081613209599]) (.s 0 (.w [1576424796323839]) (.w
  [36856498984022009, 66827355288382844, 65682358819707572, 1547974932955135]))) (.s 5 (.w [773239892079924,
  66899786733611658, 27875170878976735, 1458914491105279]) (.s 1 (.w [67553995612441782, 28067888009988519,
  1785744322461695]) (.w [28082832643457023, 37950813228972688, 30848723107402284, 67189781437918746,
  1724425163481278])))) (.s 4 (.s 5 (.w [1859349661587940, 66594809340788694, 1327866448969727]) (.s 2 (.w
  [66499356669191198, 37127482963712802, 46253435030976971, 1666103713464319]) (.w [37019405946215021,
  1377303420393698, 36938442361323827, 28154173602583461, 66062171493959631, 65862949908828738, 28007496405888633,
  1571820591382527]))) (.s 5 (.w [1133204940341102, 28402859246616575, 66946321762768614]) (.w [65955235951074851,
  2195458372132888, 37478093278914044, 36822069188467583, 67170609877253634, 28263015111458815])))) (.s 3 (.s 4 (.s 5
  (.w [67013172295095239, 36390105897662289, 40497968742178168, 36583470891086036, 1372190511464447,
  1278528264843321]) (.s 4 (.w [36871212436739144, 40328987209476788, 56278585343140279, 65670600161821976,
  65304881820837041, 1409436467855359]) (.w [36681082292142079, 66901434588476766, 36580287974458032,
  56236038976320293, 28500033051407366, 1606045825215889, 39990544582246706, 1544866098621897]))) (.s 5 (.w
  [28525209925787181, 66716304637770194, 954857330439692, 3691060630723955, 1443404618011614, 67177755360049782,
  36068173279133695]) (.s 4 (.s 5 (.s 1 (.w [67252729134252458, 1837098337054548, 36253894054604691,
  36371844646830079, 56115238627268294, 28361379695816881, 39886158833460730, 1745357974329992]) (.w
  [28432012539778013, 36576353809596415, 64599967457662914, 28177207501026419, 67493452740768336, 21370520433974729,
  1586221527678879])) (.s 3 (.w [39395227676446948, 45329226527910346, 36398507803803647, 28393455586791927,
  1799243263369660]) (.w [39686116792148663, 55969405528792380, 36568932106108927, 1865536399874896,
  36307458543479861, 31464243536878427, 1667972996731782, 28246966081719889]))) (.s 1 (.w [28080036418827642,
  36315082359046143, 2000510621946936, 31362676366216725, 45099259346688371, 28224972326263631]) (.w
  [1919130410579108, 36326657545488644, 64880270708939224, 1780746533147122, 45052569266777654,
  28261434563493887]))))) (.s 4 (.s 5 (.s 4 (.s 1 (.w [66108763374978867, 56331695732169003, 37166797977835799,
  3967450843902581, 28713627937014818, 56663277953926776, 1156754951897087]) (.w [37184803804856132,
  56699278281564058, 36838878278863792, 66058525156704112, 28775000247399065, 56939655716508808, 1119921312366591]))
  (.w [36828897886601215, 40498656454078280, 1282639128150872, 66611237695518144, 28839625980286317,
  36908064486340272, 28724542186159182])) (.s 4 (.s 1 (.w [65485411331325235, 28551029796527164, 65848182095426379,
  28306665605138679, 4299021955060310, 1391225806520319, 56507159315339858]) (.s 0 (.w [56715079028862908,
  65637623385163843, 1177908392655625, 56389152880925578, 37035499334616533, 28398323761151999]) (.w
  [56066709677112522, 1274238175298249, 28718225034507961, 65575154166150877, 37118275603136511]))) (.s 1 (.s 0 (.w
  [66700087271110670, 65961085227878406, 1356974224171821, 56665878042156265, 56236615307271774, 28422031980625919])
  (.w [56527621555050675, 66456618185002064, 65899645074222691, 36788765712187391, 1317036442014172,
  56334791383841323, 28437397735320965])) (.w [65979701524369919, 1325973377692415, 36915072110428159,
  28459740384271230])))) (.s 5 (.w [36215288901251244, 66899786975004202, 28557890386132991]) (.w [31494411223817155,
  36681068924434487, 56338564412970888, 67115701808735045, 66644630573772720, 28355305368715263]))))) (.s 2 (.s 3 (.s
  4 (.s 5 (.w [1284367020195839]) (.s 4 (.w [20905771018835223, 39653340479315370, 1039773091355470,
  30641605117865475, 37057847060539637, 1398922387914751]) (.s 0 (.w [39584964010221925, 31083194439912443,
  1530520185864191]) (.w [39678699044068612, 36963584268754077, 39543523416163899, 31108413829715202,
  31508224280379807, 1498703068135423])))) (.s 5 (.w [28456876243641988, 47352461836372921, 38601381356830930,
  67354571727261069, 55131051155195926, 926565138689716, 1334669677166591]) (.s 0 (.w [21394711684004254,
  39600906827827407, 28075548378923007, 67504036156808623, 28527594162115305, 30975580458765964, 1666708639653616])
  (.w [21279818608691908, 1709976188786731, 21799742740382191, 36859620249278095, 28296412777152511,
  31321171113480138])))) (.s 4 (.s 5 (.w [67129034827154791, 46922277581873442, 29018490690890328, 1300516097228799,
  37570757383618543, 1219466654874182]) (.s 5 (.s 3 (.s 4 (.s 5 (.w [67252522464262717, 37351509507178495,
  40341219861780113, 28609597212972864, 1295010088418814]) (.s 3 (.w [701077785742393, 37239823216513153,
  39992056751279692, 1328416204783615]) (.s 0 (.s 1 (.w [1396517206228991]) (.w [1308574529338172, 37279873613449181,
  40093211752704547, 67477234843361165, 28551722057274588, 54093979221753855])) (.s 4 (.w [46177717943489544,
  40110322633256917, 39879768217314742, 28555082949122411, 1149760913248450, 37339346159796223]) (.w
  [28523213833628569, 46296449125953585, 1301011510828314, 67372094106262806, 40040503620483036, 40007930206791811,
  54056151172544759, 37273650340036607]))))) (.s 3 (.w [28427225712152216, 31519838343412962, 37259008546355253,
  39913168388033763, 1446476265816063]) (.s 2 (.w [20948378500762340, 54093630313468143, 37321207678998325,
  67458612927539302, 1538422925688831]) (.s 1 (.w [28460299050681544, 37263308466445082, 67312170601700426,
  1457883698954239]) (.w [39982641756209314, 63056685935688272, 40090874845362644, 67385564070281811,
  1341482641539633, 37252622180155391, 28550936474404642]))))) (.s 4 (.s 4 (.w [54150078412033200, 1120088156061987,
  40176636787525020, 37340857988284415, 46192015440270396, 28600334819141140, 37436058387483175]) (.w
  [46278998798857780, 54128780642176805, 37339827196133375, 28593810313576877, 40098295997853524, 20847910239211538,
  1198269962691910])) (.w [21088908961096595, 37283820822593535, 67003139530221286, 54099582307334891,
  28580219087984714]))) (.s 3 (.s 4 (.s 3 (.s 1 (.w [39566890214154126, 63182997240171901, 37211852788911137,
  529456138215651, 1343809367572479]) (.s 0 (.w [63077470257020927, 37132683222337742, 39800672915367189,
  1062092577628657, 39986214956366587]) (.w [30824327479160943, 39948282883070029, 1094436419322535,
  63136415610155315, 39767961922557599, 710374184731454, 37204930863300607]))) (.s 1 (.w [28216900264786236,
  37217506527543295]) (.s 5 (.s 0 (.w [1025782842415942, 28482036829023804, 444418494747796, 37219480027749986,
  39979756198976570, 54045394551701503]) (.w [40065998749179894, 1116286545123832, 37206923728125951,
  39972539377295935, 28401771784527384, 46292623359824233, 63054264722118543])) (.w [1124490369606251,
  37315311011402566, 37143014614761471, 28384590932238767, 460018369931135, 46347625626107692, 39867812770930508,
  63097031104255568])))) (.s 3 (.s 4 (.s 5 (.s 2 (.w [21152888993137054, 63160277226487807, 37139937915470772,
  1538245444474156]) (.s 2 (.s 0 (.w [67516061672669103, 21160033575180298, 46300940567973636, 39778064389155242,
  1478568261451775]) (.w [37129872579571520, 39784800673503631, 67524857970693383, 1422493168435199])) (.s 1 (.w
  [21165879088410891, 28348590485425371, 1405863055065087]) (.w [37101696466779403, 67486581050068795,
  39735117664622361, 28378743825453734, 1348894608850943])))) (.s 2 (.w [67533447336927538, 63234310784275652,
  1625309542713881, 46566954593421611, 39759991634227838, 37099721344417791]) (.s 1 (.w [37019525715066879,
  28288340478306924, 1428720792293678]) (.s 2 (.w [37131342245413309, 63208793177063423, 39884578572177558,
  39616572407505202, 28330511429902684, 21265521823320538, 46471020823697538, 1425389556152323]) (.w
  [28295897041625439, 1350836797922735, 37089894459244543, 21213362487092189, 46458878721710377, 63198007384242925,
  39710652281539383, 63177270470999307]))))) (.s 1 (.w [37052579783376895, 21308468802556788, 28283894340298298,
  1603950105049299]) (.s 2 (.w [1509706873292400, 63225148412526591, 31292582852434364]) (.s 2 (.s 1 (.w
  [39996178656652338, 39565376584297163, 63223292986654719, 46477395664367631, 28261117885727630, 67267022209195334,
  21328605519038151, 1566054537705360]) (.w [39634509078236506, 46495269827126092, 63187215261368319,
  28361444030851101, 21275416562728067, 31429952614760178])) (.w [21191712288964472, 37058441069121117,
  67401231299788090, 21285246945332821, 39685912396202693, 63196148793343999, 46469307536898990,
  28352134826525834]))))) (.s 4 (.s 5 (.s 1 (.w [37125559867670527, 28401862582665398, 1538530419556315]) (.s 2 (.w
  [1520360418448835, 37206179428827108, 67525682221756836, 63146602050617343]) (.s 2 (.w [28321094438999653,
  46453341607594764, 37197648472920165, 1367661998739334, 21256174070102816, 67397589108540545, 63111692556435455])
  (.w [37174572473016390, 39836681534162434, 1343329617652030, 63101247195971583, 21121210978262671,
  21186011375306026, 46361830974533988, 28425710638911671])))) (.s 1 (.w [28277893892270884, 37123979319705599]) (.s 2
  (.w [63183229531717631]) (.s 2 (.w [28329963696141780, 46477266765721422, 37115122374562034, 21246966371452232,
  67496545006807865, 63152992961953791]) (.w [37125559867670527, 39765283242118041, 63139132769991002,
  21313964368895529, 21182094209072184, 46473446402435751, 28355755920312508]))))) (.s 1 (.w [37088930455693738,
  28323969287323647]) (.s 2 (.w [31483210048035865, 1618903099532651, 37191884065430836, 63207212629098495]) (.s 2 (.w
  [21289435122506118, 39601248047762206, 158673953937995, 63199653486657535, 28336567714615965, 67281522027850396,
  46464615910371566, 28382658293205348]) (.s 1 (.w [37069326756269115, 21268200240720101, 63216283600027647,
  250361954774102, 28393157645006675]) (.w [21257755506695930, 67159201552615718, 46400300815519336, 190309419295828,
  39742605118448051, 63171615940149247, 37103650633274216, 28408184328510658])))))))) (.s 4 (.w [28461284126795445,
  40036998932679169, 37124688217446600, 46325653772664063, 63132655541173108, 28315477387704584, 37294678499917823])
  (.s 0 (.w [63167767649452031, 37091205673543001, 28425089961168704]) (.w [28471884566211495, 67257744928083261,
  46386160842591472, 63118245343556738, 28413384490052163, 5289096818130, 37212833603125247])))))) (.s 5 (.w
  [28214727760377185, 28839983838134271, 775685046012989, 67075100046885181]) (.s 3 (.s 0 (.w [31090617030407303,
  1812753037103445, 37113819378926447, 28319914838196223]) (.w [36932623363869357, 28383823951560703,
  36642543162054797, 21234388620942396, 67476136733956571])) (.s 0 (.w [28817929987518052, 1950128943212720,
  31377725911383102, 63125230293352447, 28394394666501109]) (.w [66961083371310092, 28627929513158068,
  37144290071136348, 2000294477774606, 67553994730482529, 46471965991511032, 9055028010549247,
  28405079581589546])))))) (.s 3 (.s 4 (.s 5 (.w [20876159957858764, 66929678064972821, 28979111578056495,
  20474016999013108, 36369666888856630, 28706008318961508, 1187816155381759]) (.s 4 (.s 1 (.w [1004209093428909,
  20725520025592842, 40038717606670708, 36925309077796575, 30039005506686206, 1297217562345471]) (.w [506632633085150,
  21155086664807516, 30180702999038729, 1299622744031231, 39979901101035138])) (.s 1 (.w [36807388690382847,
  39758686658890718, 28844736579074920, 28615423042753011, 21076541284270619, 39504765698657046, 1441635511777482])
  (.w [28792531681970234, 1327041815248895, 39832159319647150])))) (.s 5 (.s 5 (.s 0 (.w [31482522712325245,
  38567573124836849, 865521809489919, 45048184770542938, 28798317251718503]) (.w [38749057969660731,
  45149602562814889, 36085696745701375, 29106010582256329, 67074471122494724, 1010617860320509])) (.s 4 (.w
  [20853543966126977, 28887079866737704, 1310983738389724, 67314439615294370, 36100405919792584, 28712028172451839])
  (.w [55079148691590489, 1292007740641851, 1103088535232197, 31333882995603224, 67480121226903403, 45204565150138367,
  28788534218713815, 28681467512045890]))) (.s 4 (.s 5 (.w [39604204716063955, 31230322398241155, 21149863844427829,
  21231165656223266, 28621236314206583, 64558335042449277, 9164811955214695, 28527653816369151]) (.s 0 (.w
  [39555690733857361, 1814208911008658, 28372004201562111]) (.w [28500509623058431, 21463021229939868,
  28483279192983784, 9078777290493736, 36459381751825429, 36483805324440680, 39477145228103575]))) (.s 5 (.w
  [21377258078492729, 28582423239327743, 39489372549667774, 64635984761487663, 31021279694728955, 28491666668078788])
  (.w [30830649892732288, 28330360198660095, 21582383924184603, 64747649008653135, 39361485760026881, 29617225826821,
  39289333589072304]))))) (.s 4 (.s 5 (.w [20945152528218646, 40504496609946339, 930599153958911, 28847873027751260])
  (.s 5 (.s 3 (.s 4 (.s 0 (.w [46176272263873427, 1046044474629157, 40259581655431399, 28572939951538175]) (.w
  [37320379584217087, 46203896007409192, 1018597235450457, 20857532705456460, 28541005811541173, 28502384638844843,
  40130320760305777])) (.w [36979001341760634, 40189349407737555, 20965909865338061, 28586546407931903])) (.s 5 (.w
  [37420160264437759, 28694908269013080]) (.w [37343400608923647, 40002638549230403, 40134030158348334,
  54155769336263964, 229627642903924, 28493900957137013]))) (.s 3 (.s 1 (.w [21195698775421179, 291589051923992,
  724784321134591, 39875576879016053, 37236705408779029, 36827547826856457, 28416444461117050]) (.w
  [28471880325549628, 37271893462736215, 21003765077281569, 557067570286101, 286903815372799, 39952818639296670])) (.w
  [37270753234957481, 46238597118618291, 54069978448656244, 237798589096735, 39955016083390536, 180869662769151,
  28403464638578263])))) (.s 5 (.w [67129653369099920, 36197067598355872, 28647638022750207]) (.w [39543525182490379,
  229319866364962, 28436325631787007]))))))
theorem root24 : check ⟨false, false, false, true, true⟩ start tree24 = true := by decide +kernel

def tree25 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [66755750265903873, 1381192762916863]) (.s 0 (.s 1 (.w
  [66956273323012348, 31118721904170732, 39925947529548539, 46103758964553373, 56248425855020533, 1624253552132095])
  (.w [30787084021452258, 40043597822825036, 67148756153299550, 56340717217464149, 1612090204749823])) (.s 1 (.w
  [31200570104242060, 40055140143082562, 66948370645335175, 1453210774536191, 65779277807991254, 56222871222141671,
  1594905683752873]) (.w [45797765057590318, 65665737460014233, 40017070895721651, 30705168501725701,
  46106920599158783, 1684576126398097, 31464314046554967])))) (.s 5 (.w [45152530558781557, 1439398159712255,
  67193702253389096]) (.w [39732846500133021, 28076805264346050, 1871987265765375, 31493382530287260]))) (.s 4 (.s 5
  (.w [57012508336471808, 45965799436718904, 1325461267283967, 4063042900029434, 66774111004110121]) (.s 0 (.s 4 (.w
  [46248414001758207, 67507952426659491, 56495592289828560, 31402327163845127, 1482749191848469, 40482575147461848,
  56549051291067187, 46186648031820776]) (.w [39985803424863457, 1833959816899940, 56149108546718884,
  66364051134901478, 1579820230644251, 46330121459597311, 67035919564594885])) (.s 1 (.w [66056212895102325,
  1450118398083071, 37093987804166676, 1737480341742157, 46162919896584651, 56433162726524186, 31484929709979503]) (.w
  [30906585671518652, 40072457743966565, 46107607793926143, 67022863562464670])))) (.s 5 (.w [66998260002193407]) (.w
  [46370257625685302, 2200266586461176, 28283287357095935, 67273140018588560])))) (.s 3 (.s 4 (.s 5 (.s 2 (.w
  [55471614970964739, 66356767970381359, 45129219368952827, 40250579998210103, 45290517585558282, 66719259685836123,
  1295843172810751]) (.w [36086452659945471, 40506696223445571])) (.s 4 (.w [1558763890802687, 65409923912512386,
  1195347718319716, 56382224852759526, 40169634129686329]) (.w [56131237668389439, 36527769139544063,
  66722009058902976, 36652530992528885, 39912618479248716, 1597514872270855, 40018170967736203]))) (.s 5 (.s 3 (.w
  [1454531826044004, 55384134392285424, 31498809199460714, 66796431203709122, 39966286456006360, 45131653785321471])
  (.w [4440996547959934, 45045891878354943, 1524070657231904, 40195465244208124, 36206033222829724,
  67087940167348108])) (.s 3 (.s 0 (.w [31402465535001635, 45157473644284363, 28249620262917345, 45310454379119860,
  1863639817806006, 55765236895973375, 39961270106479829]) (.w [55918687671505420, 1795249474639752, 2011970822077948,
  45074451013064287, 39631487019220737, 36222311065452543, 31098038318031719])) (.s 0 (.w [55908221662269049,
  45128836286775295, 56029066297756485, 1754430914318890, 40033494092943865, 28267540935056712, 67541763831198300])
  (.w [39325274563991819, 36083423127169776, 56064510217158655, 36409568786382733, 67478681270498750]))))) (.s 4 (.s 5
  (.w [28819367995113471, 4329065805869280, 66614305303466334]) (.s 3 (.w [28070531857121279, 56491607659654560,
  66399387915558878, 66003079942842838, 56257811567260150, 1273802984724578, 40276284999331765]) (.w
  [46178480055935346, 56292263131226638, 65903915612125984, 66168552663965443, 9110420000135066, 28562013554737151,
  40031912867609279, 40347268708248235]))) (.s 5 (.w [36134350135230463, 28475491367679435, 31285572670199222,
  40260680121547415, 66902264941061069]) (.s 3 (.w [28273254313492479, 36718195723538099, 28422243523177033,
  66250112034115789, 56195461329306485, 9330085731372, 67278019310956628]) (.w [28271338700369532, 56248618814010499,
  66449607015211827, 67427482172095796, 9124708959859107, 28415641069289471])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [66435997962078582, 46937807937032097, 67428581662098716, 1293025674264575]) (.w [63129857979193418,
  738435067054634, 30292920776262347, 40224258948691302, 1358584055070719, 39607163017953546, 31125596909249853])) (.s
  5 (.w [1261689592872959, 55100132321127776, 67347837120140209]) (.w [1435343710584831, 39439157331993105,
  31311349542265676]))) (.s 4 (.s 5 (.s 3 (.w [54145436200208729, 28675340752537281, 1169124457709567,
  46616758154597421, 4451441704230429, 66977509072951659]) (.s 1 (.w [29134519638703666, 54385555961544703,
  40467731816092285, 66809079434200329]) (.w [29052811600378330, 37674630855140443, 28894831569450750,
  54220285619994623, 54305509691246547, 1158173193654264, 66825364604511789]))) (.s 5 (.s 3 (.s 4 (.s 5 (.w
  [40367539643405876, 28577231803373790, 37371575594385407, 46127687648035478, 54233602521669710, 1204759224636048,
  40122761012962580, 67421504760911137]) (.s 2 (.w [54092948429602815, 31300967350461062]) (.s 2 (.w
  [54117550002274303, 39960788329731488, 31437237332516240]) (.s 1 (.w [46212267556995071, 40197672299297746]) (.w
  [1228092587159540, 20914781337195528, 28578721218013987, 54082366504440505, 67275062229286440, 54149435839479807,
  46226870367634407, 40123310170693833]))))) (.s 2 (.w [54063742651990015, 67426109369318166]) (.w [37281242527321783,
  54044226320596991, 39996045103519860, 28475545559732268, 46304312206635454, 67272385239060386]))) (.s 4 (.s 5 (.s 1
  (.w [54318417032773631, 67110480225482712]) (.s 1 (.w [46172421603711805, 67178168407345110, 20715077259630592,
  40169008326117568, 1123770258510900, 28722074398261514, 37418111832761886, 54230799699935231]) (.w
  [46183303324102505, 37446685982457855, 28645004010144163, 37484145809307341, 40327476314914042, 67109037340132053,
  1148584297659851, 54209072231425408]))) (.s 1 (.w [67404048880598001, 46235907056992255]) (.s 1 (.w
  [40134786804124924, 66981150180147469, 37492132631052671, 54064882158594734, 46275145878208511]) (.w
  [37364978524618751, 67115426879485608, 40139597394308398, 46264885753043719, 67321516712198676, 37315091353027377,
  28629801057748409, 54124448345867021])))) (.s 0 (.w [40146880433407508, 63064276117487615, 28583149954483063,
  46183150081115569, 67141404472242677]) (.w [37257844860387327, 28581716105358417, 66865013689669674,
  40015351804310139, 46310660789540426, 67083061253629013])))) (.s 3 (.s 4 (.s 2 (.w [63109905850040319,
  31012964611536825]) (.w [31161122317168906, 592432255166150, 37195138453769154, 37360048804918425,
  39979894758908124, 54075568618227308, 46300640804077567])) (.s 2 (.w [63109905850040319, 31404252063896138]) (.s 2
  (.w [39744597638242334, 46399333583126593, 63090870554984447, 67504654654706503]) (.w [37126950139364943,
  46263024796186592, 128815537996534, 63118896363291216, 67044855758058186, 46382416981393407, 39843284898838678]))))
  (.s 0 (.w [67540045236720293, 54100352285104863, 28460553967358954, 46246214978502655, 46369265752602691]) (.s 4 (.w
  [20928107060126967, 37283781497422638, 46273634049720319]) (.s 0 (.w [67275887540348070, 34544617358022,
  39986145868415881, 28467482419593758, 37254799439321870, 46379462043893759]) (.w [46272734836898698,
  67343232273013720, 39984702697500896, 28631505223137874, 37154073131613115, 51402168598527,
  66994068823493793]))))))) (.s 5 (.w [28893585029988351, 67118669679455557]) (.s 0 (.w [39658422797838139,
  63185707793662163, 28460995923935231, 46563737373854533, 31305090556675132]) (.w [5291399708671,
  67425283597575135]))))) (.s 3 (.s 4 (.s 5 (.s 4 (.w [1158472938815487, 29472219126292855, 20659287598962324,
  66441499172396524, 40356408401451946]) (.w [1210580382270556, 20687176699707740, 20834653316082886,
  29297861711626239, 39782268006755697, 66739334380065894, 29153427239658730])) (.w [1290964089962495,
  39954293979081572])) (.s 5 (.s 5 (.s 0 (.s 0 (.w [67047394520875779, 725827272257338, 28921806431792603,
  67271145785368185, 985995223401881, 67522246248959735, 55339932054454271]) (.w [28776716734730618,
  29000252818436569, 55195185670339572, 912288524953525, 29242828690413148, 36075113946284031, 67165181509438725]))
  (.w [814474915230613, 45138113416134655, 38690509398102888, 29265582747670441, 67128622676744599])) (.s 0 (.w
  [55211200321458554, 31503415134282770, 28883626975220814, 45234811415015788, 39817921685249155, 28912276727660543])
  (.w [31368793147251588, 45100455142883327, 9462432895269738, 20930514404397685, 28982776559304096,
  67364261693131961]))) (.w [28999097827708162, 9085691264703738, 21205527678319957, 28542978259681279,
  31100175316662099, 30098375715665999, 64476243623902925, 39713550524785670]))) (.s 4 (.s 5 (.s 3 (.w
  [36300933172712309, 66716868156324054, 923727206285311, 29060694355468908, 20713568753584266, 40505257440259575])
  (.w [66686691020399322, 4379630497326811, 28779441979129855, 20584445332165697, 37560281036993509,
  28941417702137845])) (.s 5 (.s 4 (.s 3 (.s 0 (.w [40316205172523007]) (.w [37321350949819204, 40179591742941326,
  20862087344575893, 46154886793920511, 40272091654318027])) (.s 5 (.s 1 (.w [46175708795371519, 66475036048626024,
  40465604690709625]) (.w [20793694257678515, 66761247552580218, 46041979184074759, 40279854458609506,
  1060135875969037, 37445449031876607, 28782718078895657])) (.s 1 (.w [46203815061356543, 66073233731774846,
  40336824534683981]) (.w [66789284367738544, 39945738719493616, 40160831890083657, 46134880003970907,
  20839594819092637, 37332611651076095, 9118872614346367, 28702917570919933])))) (.s 1 (.w [46240179989445702,
  9215350549774335, 66785436729302019, 28715753050002109, 40208042989573612]) (.w [9176180448034815,
  66766745629704085, 20991127289040476, 39925400632059295, 46172159417547889, 28659656020832461]))) (.s 3 (.w
  [114074331381759, 46122056654963235, 40018858452912974]) (.w [46147705115377235, 88716844466175, 28487044998112533,
  9053246643082083, 40036724070331711])))) (.s 5 (.w [3677660460263302, 4118496527984506, 726502308052991,
  28765134095202335, 67293754929456971, 67036950632644131]) (.w [28195153659048218, 46278036381072608,
  39650176605509291, 67003758650475714, 40155883443695252, 28666609173464681, 9063617945141247]))))))
theorem root25 : check ⟨true, false, false, true, true⟩ start tree25 = true := by decide +kernel

def tree26 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.w [36436115043901487, 1751321513445333, 63893997005150175,
  3878528539357477, 36574492552230034, 1464480768720895]) (.w [36799927567310034, 56696184204661850, 1263507715943501,
  36461592283447295, 1435112540548044])) (.w [56900346647948282, 36959396172922879, 1686573301444522])) (.s 5 (.s 4
  (.s 1 (.w [36331987350323199, 3818742449076009, 64042252332866118, 67158720604086644, 67489948049666080,
  1953291808204551, 1638376341342314]) (.w [31410230078015573, 36375142566530541, 64107643932770303, 2239299334180108,
  63874011626918936, 1569685833306877])) (.w [38268640288835964, 1619189875137668, 64120906791780351,
  2749540265303027, 67498675934743097])) (.w [36806203052731951, 28162639828120170, 31358692131303638,
  1902086396575743]))) (.s 4 (.s 5 (.s 1 (.s 5 (.s 3 (.w [1452708724698306, 56933263828392692, 36607689890988031,
  1383333354391591, 3642136849196445, 66787294634089243]) (.w [3182005074937997, 57057575375470591,
  66632848887571570])) (.w [66945280865144998, 28809553667199155, 1634355315212287, 56884711613476606])) (.s 4 (.w
  [37164816589503138, 56994705207469600, 36713875640946772, 28922862951813536, 66343159336121119, 29198093937892257,
  1334257360306175]) (.s 0 (.w [36716729749073818, 29020730943159127, 28889137759147691, 66727712618665657,
  56808399900600749, 3639727491595033, 3219508626452857, 1496023008542719]) (.w [36570047356673380, 1166034851529766,
  29400328857297480, 37097591040638975, 66884668854268065])))) (.w [2358936966843198, 28797728421658202,
  1697960706433536, 56435185887944860, 56980336377362234, 37117313530462207])) (.s 5 (.s 5 (.s 1 (.w
  [28723320623257967, 3308705599722180, 28897919005635884, 3027782378134158, 63946084442963967, 66992833656192094])
  (.w [66988780073776172, 2988751067649603, 28755462436383526, 28740924620298342, 63944297736568831,
  63949410585978891])) (.w [3553759819792053, 1924290297602039, 64164239753236878, 28741165230587903,
  1688868973693352, 67337666705196924, 67196311413029055])) (.w [28283439414480094, 37018769800822783,
  2496097745100874, 67511801888934502, 28474231703529793, 2085118838741491])))) (.s 3 (.s 4 (.s 5 (.s 4 (.w
  [56762088682182560, 29849748307451401, 36092387055448437, 3601175484590614, 56555167468133540, 36480868415226817,
  1298042196066303]) (.w [36553264065413119, 1608942288523093, 4230715070952877, 28930904434018941, 28797446748062401,
  36399069449000903, 1506078604366061])) (.s 1 (.w [36510290801894211, 1730156694926285, 65052475648395034,
  45179707300988640, 1581510037602303, 56371044462512890]) (.w [40001952060906125, 1384567691368164, 1512906652467729,
  65189976069503068, 56300494225079124, 29943206437026031, 36860577565376511]))) (.s 5 (.s 4 (.s 5 (.w
  [1604547036096754, 63959103864155051, 3895913950433926, 28783707519486030, 36266635127947263]) (.s 1 (.w
  [64142353747940298, 1743237682768504, 67209092133574245, 56531598052957909, 4238961210300352, 28700017471535202,
  36204444001501183]) (.w [28644984768282484, 1309941815443880, 64054814906877760, 36960915437430745,
  1654245678307831, 31523136147871348, 36271651649748991]))) (.w [64219837785613770, 67402124800285298,
  31304539314931326, 28513584140732407, 1880583512127686, 36136480439009279])) (.s 4 (.s 0 (.w [28517393928175862,
  36362155200610303, 56316851592254689, 55949481333175872, 31415315357468906, 36693887205399912, 1875805999279835])
  (.w [28677887417430898, 45155180059094528, 1818810607127432, 67519291184272431, 36593671117733887])) (.s 0 (.w
  [28137341150113022, 28429438229131701, 30921978900487623, 36205887110512639, 2275237116113423, 45059235520394089,
  31167100671811227, 2003810998151543]) (.w [28500453585899601, 28114101281738260, 30843020012742484,
  64398407581708484, 45353002679540422, 1861337106754772, 36384970066886655]))))) (.s 4 (.s 5 (.s 1 (.s 3 (.w
  [67066154899561940, 28785363278444733, 3964977278795828, 36367996408564265, 3134914003166333, 36639232130809855,
  56714188868986916]) (.w [66349072780378456, 2815508699730423, 36471968924434431, 28813990360678678,
  3432469483336862, 56838868648313725])) (.s 3 (.w [3900105619722606, 36743658404807654, 1265841608159776,
  56773290123746866, 3964083361981158, 36696406735454207, 28937251717328063]) (.w [66305570915199816,
  56884207627335708, 36778457790676991, 3539260651891075, 37240002142593442, 28934944811445655]))) (.w
  [28773424198604520, 36917408572637183, 56555670254654065])) (.s 5 (.s 5 (.w [66990083244813100, 66819522267241128,
  64043322502545407, 3619731017888523, 3229953659635798, 36251536367637730, 28759547756300739]) (.w
  [28724328958787583, 64129830793756307, 3843480906985608, 3762322745203039, 56721269420092000, 1654157771389813,
  67256717475797618, 67165248548274288, 28680858933239233])) (.s 5 (.s 0 (.w [31400678235597795, 2386423495666185,
  56409286574087048, 67127384511766455, 36823901677053058, 28481680486432767]) (.w [9232402968027315,
  2516371228212850, 67420679733520895, 66899166723854158, 36840786356076543, 65575836557153023, 28495210800727880]))
  (.s 0 (.w [56681135252988676, 31020796966694936, 36776533645328383, 2548878986001090, 28365403314985668]) (.w
  [2499192555167624, 28366821579927603, 9129753735037972, 31337249946665202, 36799554670034943]))))))) (.s 2 (.s 3 (.s
  4 (.s 5 (.s 4 (.s 0 (.w [31070343821479581, 40461272229895678, 29451530087550615, 1315703101587455]) (.w
  [29490908253860087, 37184377191397208, 1285947568160767])) (.s 1 (.w [64052117185285778, 28991860753914481,
  37119622076457980, 31491731039864692, 63892360133410571, 1412391405355007]) (.w [29224555664703747,
  29164726121631278, 37171077379321742, 31467955293656232, 67487818031849362, 1292269760020479]))) (.s 5 (.s 1 (.w
  [9279063136569702, 28569108236655850, 37156001775939242, 1560550597197823]) (.w [28867123328401014,
  30820415008815090, 1524165090497481, 30886933340238474, 37164798688886783, 40368363669547813, 1544370137800752]))
  (.w [1913873114581972, 31108620864991275, 40167565933298877, 37010729622044671, 30377585533402088,
  63316162434207428, 1652156843483938]))) (.s 5 (.s 2 (.w [64231153688011561, 47415005523191132, 1452523579768831,
  67512076723224774]) (.w [47488252051343352, 29170055740579908, 31378207174023634, 31197817985063396,
  29000172285105152, 1570054960387314, 64060433652252671])) (.s 5 (.w [28500615147753127, 36980107193715739,
  29017286196180991, 1719567466364927, 31138104471240775]) (.w [36931908382228479, 1969390841959604,
  30897793754320448])))) (.s 4 (.s 5 (.s 4 (.s 0 (.w [28987885043978312, 37339382588279113, 29641459213110394,
  47302228965469694, 37538840308518685, 29276431129335050, 4257309255807554, 1254061730955263]) (.w
  [31217403383683591, 67063956345650032, 29451540824132452, 1160794499500803, 37414731425775615])) (.s 0 (.w
  [40475015889088734, 1425035789074431, 46957262068535772, 67250873517160616, 29479360616713544, 37233121020466516,
  31201735227426511, 28954594070117468]) (.w [29012849172749412, 29325579119735296, 67041899880436008,
  31368861380301019, 36958208026122679, 1179768113750727, 37147687539179519]))) (.s 5 (.s 4 (.w [63098610962785315,
  30920810144759713, 1416750025988292, 40369806943307111, 28927891380168482, 37290555331313663]) (.s 5 (.w
  [63127519961860679, 1583133779335331, 31196445668182900, 28831393903542271, 40295658670884229, 37283132274808594,
  37247215269736967]) (.s 0 (.w [40252846194363804, 31022516274960826, 63234425541885951, 1684955401727225,
  37157776088817498, 28698884496044359, 37190991873343135]) (.w [31449468723522307, 37185964287721471])))) (.w
  [28573858182321358, 37029024720413085, 30862605664017914, 1821552713905997, 63245764255547391, 37140303293496469])))
  (.s 5 (.w [28576744831085223, 47301816868299156, 2952189235304120, 67008705566826653, 63900687837222799,
  28724797198411318, 64023187695861759, 67136045441412066]) (.s 3 (.s 1 (.w [47685408541478482, 36958364450280946,
  30886519282038934, 28477832195735551, 1804172335054825, 63554496912841146, 31328042316551223]) (.w
  [28503294827117862, 63606335349981183, 30819174303343757, 37034743861193050, 28774854290776431, 63390798258360169,
  31271761470657061])) (.s 0 (.w [9203141965171662, 63216612627845187, 67364329378986621, 2341071099437812,
  30975441806825422, 37072059140100882, 9047768675929366, 28494599748059135]) (.w [46570159130276376,
  36994089170170990, 2018590053329074, 28840140166215528, 9069940137000959, 31436756693431549])))))) (.s 3 (.s 4 (.s 5
  (.s 4 (.w [36988643379608973, 37290417892360191, 1339664403664081, 29896065468992552, 1113696259207196,
  40413719301744069, 29310834212623996]) (.s 1 (.w [30917167898823698, 1434397596591523, 64082564792540404,
  20912367871657015, 36743960613355519, 29106788851985448]) (.s 1 (.w [20823588056624583, 31341100385731587,
  36830929214871398, 1324079192947973, 29069013728180502, 36939445430684944, 29170043484897279]) (.w
  [29082952648848091, 31182771205931517, 36939579054915084, 40208796674901695, 20892514555504124, 1360578654493350,
  29204265784311807])))) (.s 1 (.s 4 (.w [1172890280742540, 40376128628873049, 39991644540636349, 29610265843808557,
  29983546904093500, 1472883258408522, 37007362367684607]) (.s 0 (.w [36891226452000767, 30134455224168559,
  30377926421198731, 28961972702167680, 39983466008321315, 28780162110529237, 39823211828572249, 1710105212026458])
  (.w [29254779805954076, 36724444281962495, 21289502773935330, 1681845442004355, 28930836276692070,
  29078749664742398, 1519743146982475, 36881947744383381]))) (.s 2 (.s 4 (.w [28880833442833355, 37078761904013311,
  29325358230974435, 40350702816914686, 9610762680170151, 30233140613783788]) (.s 5 (.w [28960311641899007,
  36838921926968531, 39968828737310731, 29119907683692616, 36981299928073322, 30741457777934192, 1622334208405746,
  30551374110727234]) (.w [1815310211932035, 36901603092987903, 28982447121308308, 39985116470650239,
  30274574677437323]))) (.s 3 (.w [21309360134498009, 36756536277598207, 36943958970620048, 29514197066658552,
  29251101300918033, 20870109833889047, 39951994608611444]) (.w [30022852711833095, 37292274733533422,
  29201401755483095, 20830937567187149, 36801135217999871, 40080018100256340]))))) (.s 5 (.s 1 (.w [29003820441981477,
  9520674116522808, 28732389814098844, 31178508011527136, 1730357259489503, 64203095285956607]) (.w
  [29165392885635279, 31418478005942648, 64144172336209521, 36073570962319958, 64327174091028906, 28964091213119487]))
  (.s 5 (.s 2 (.s 0 (.w [39908424074153452, 29087721260085312, 36645902820391337, 1599935085720700, 30857109266386830,
  1845000087965001, 28618432245137407]) (.s 4 (.s 0 (.w [28731891455015688, 36677239626783838, 28852860331350444,
  36563359078182155, 9262290967237326, 1740894412236685, 9324133481447423, 31040245342635177]) (.w [64368995598366884,
  9360142487257087, 28827290270229716, 36593054869807988, 1725017895568278, 36643697711127867, 9383882050864840,
  31080239746354361])) (.w [2053346930953313, 64452409547554815, 28462965114166958, 31017227283001723]))) (.s 1 (.s 4
  (.s 0 (.w [39852692755394594, 36699445579858327, 28608055604150271]) (.w [36724784408114318, 64247698617775983,
  30981007919231458, 9316849216913407, 64619537992859443, 28631750692488742])) (.w [64184546886595431,
  30708124220527835, 36738759566769904, 9480378260185621, 64675084155729122, 28482161522769919])) (.w
  [30831337887751251, 9278641187848191, 36764035334478377, 64418213060640522, 39765007829699467, 30592263055681196,
  28755712456482705]))) (.s 0 (.s 1 (.s 4 (.w [1881975576607914, 30245370324866568, 28537824298926079,
  39575615846341441, 28696436255011380, 30394763573132947, 9066528327112295, 36704030498669894]) (.w
  [30496057613205797, 2079941979559369, 28331116112904191])) (.w [63392480965108086, 30221047348781660,
  39852761418525366, 36803781571609787, 28924183655212654, 28524011684102143, 30682079605046293])) (.s 4 (.s 2 (.w
  [28551777773563453, 30675895124225628, 9239196208201727, 28902045246259417, 1916328626958146, 36760438677064167])
  (.s 1 (.w [28586979424312674, 1880866461692943, 39644816571752403, 15822050925373, 9174737339023359,
  36669661081972330]) (.w [39852693279851008, 29974817924655081, 29099541225939356, 9088356956766207]))) (.w
  [64719253551736988, 1920859294319336, 36383681353971722, 36653256179094507, 9046231917527039, 28368781441496540,
  30775743659357355])))))) (.s 4 (.s 5 (.s 4 (.w [37207542203416575, 29658164976933931, 962995932484946,
  40453988133559835, 29061980495571585]) (.w [37108517437439999, 29212321648972550, 29523196145448291,
  67276986890112208, 28953626295256654])) (.s 4 (.w [54107794726175564, 29921768828705912, 28263231405005175,
  40365134200211976, 28874017038467041, 147958308404425, 37148718331330559]) (.s 5 (.w [37084396901105663,
  40277104160518116, 31049452765379964, 28753372473409124]) (.w [63383087357844372, 186028767687929,
  28663950263319875, 39942852975644744, 36997741640941567])))) (.s 5 (.w [36395553322257950, 67553995054713684,
  66799249541856843, 64041948113010687, 57838641048059776, 264640939009556, 28777022145695872]) (.s 0 (.w
  [28650386801819647, 30676996051179295, 63570010293896064, 30881365303288156, 36854862573131055, 28524800648321566])
  (.w [28551274271296636, 31272860517801673, 40084826914478743, 36941735267401727, 9108264017245898])))))))
theorem root26 : check ⟨false, true, false, true, true⟩ start tree26 = true := by decide +kernel

def tree27 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 5 (.s 1 (.s 3 (.w [10103766937811907, 9940486242304667,
  18157472460046335, 3862722631237200, 36323791358881961, 66973109231304863, 1478588240936532]) (.w [3931717628166154,
  36383389518921727, 10084449727081178, 1592301062241887, 1264880098143426, 18160011523247838, 66981356240325955]))
  (.s 4 (.w [9974531485262149, 3834136162689766, 18068068420812799, 1363955894167220, 29385416154503879,
  10179837552493167, 66757330529629776, 67257607871768138]) (.s 1 (.s 0 (.w [29384044410192419, 67011799016136907,
  18219938464399359, 36248720889656758, 3894127038754296, 3681233992727145, 67109997946800686]) (.w [1554915600105471,
  10004720247481699, 29612235355848749, 67059567483640400])) (.w [29365577959528897, 18171972269637631,
  18289583455050794, 4039056709765684, 66932497353931603, 47175165260654992, 36241363838994512, 67173633230203023]))))
  (.s 4 (.s 0 (.w [9933496847920092, 31120783880090174, 4074929053418373, 66944315804974750, 1481454479474687]) (.w
  [1415479432138517, 31204414945029579, 9968141513231210, 10033387200839679, 4130384246189685, 56823462179829690,
  67540251437181674])) (.s 0 (.w [1556908464930815, 29273548996065099, 4116435010037123, 67396696840158697]) (.w
  [1509973062320127, 10012736429202249, 67334781303390373])))) (.w [30259455863279918, 2162676216757315,
  56338097755977717, 36832622246265344, 56715912462096888, 1687956507066367, 31045540212680679])) (.s 5 (.s 5 (.s 1
  (.w [36397081651747805, 18281334522119236, 36226846550917119, 1744310851384206, 67256096360082463]) (.s 4 (.s 1 (.s
  3 (.w [18293537023983615, 29509593750980429, 55520327550222349, 36203618870746399, 67254791100405257]) (.w
  [36289312555270143, 67197204896573226])) (.s 4 (.w [18250786170502216, 67166625023151420, 29373901600561301,
  36183759439003647, 67251973539502283]) (.w [36156683965169663, 29467883340044436, 67346531841452738]))) (.w
  [36125073005871103, 67453665515201655]))) (.w [1722591123341311, 29345760073718938, 67484108954683726])) (.w
  [2076221550624767, 31256716697806518]))) (.s 4 (.s 5 (.w [1358532774742062, 4387876910525238, 3332491462162075,
  3867677956041976, 56849905116774399, 66948600369514050]) (.s 5 (.s 2 (.s 0 (.w [4101178502720841, 2058495899992117,
  56803871472081482, 54159331444129791, 1950825085343813, 67533173170724042, 67290180488608454]) (.w
  [37251316510097407, 67222012560769227])) (.s 0 (.s 1 (.w [2233825997527277, 67073511107013008, 56624299074650111])
  (.s 2 (.w [4151003620882900, 56588456379740733, 46379255885463551, 2161823655312125, 31349073611689089,
  67463972192913811]) (.w [4390148074098428, 31324337502169266, 2290407727573741, 9388194442863822, 31500527396732743,
  56566162397331455]))) (.w [56742221696729087, 37207254146232968, 30585392841586550, 67348462130145619]))) (.s 0 (.s
  4 (.w [54370991182649941, 39961269163531746, 1764384944615653, 46337130846224383, 30964996823917981,
  56533751344253484]) (.s 0 (.s 0 (.w [31262483705831942, 46287309225590783, 2143354331607321, 40527312004147054,
  56519986340961326, 56402985226032523]) (.w [31371060952936673, 40480651257848264, 2191333247323332,
  2312295492810113, 46335000542445567, 56415976802256808])) (.s 0 (.w [31077559750443957, 2367407519478247,
  56523792331391086, 9282779318737664, 46354173276454911, 36996791756317080, 31514340426247382]) (.w
  [31254856899622417, 37013550903524856, 9355366395217068, 56497948368666072, 46362282174709759, 2270721678478490,
  37086788642459196])))) (.w [30898958292879431, 2461465123179928, 67246062894222055, 46124038457495575,
  37044539604598783])))) (.s 5 (.w [2069487041904639, 3143530136163673, 67156403946726079]) (.w [2362713049137151,
  67521975115328487])))) (.s 3 (.s 4 (.s 5 (.s 5 (.s 1 (.s 3 (.w [4129972335539356, 29806936989933008,
  18153529161618765, 10085271777634905, 36192967848886271]) (.w [18143264037268010, 3964290140830399,
  36320442478231551])) (.s 4 (.w [10076886629613567, 29554812737698324, 36070460461112993, 4178902500065431]) (.s 1
  (.s 3 (.w [9895333408525979, 29348922418700195, 18244728558738645, 4223156010846493, 29506083317893394,
  67164423950613067, 36171458652667903]) (.w [67491322375716940, 9925021223037684, 36323809732591615,
  29575008951965803, 4193882130776574])) (.s 0 (.w [67083542532788092, 36211659546558463, 3964014411439282,
  18335790806107267, 29328333957133250, 4135264573043381]) (.w [67240977462177969, 4174296720185377, 9962718432847408,
  36250692209344511]))))) (.s 3 (.s 1 (.s 4 (.w [1491006486740991, 9990736823605599, 36208295940077354,
  4342316235494969]) (.w [9857694574439931, 40343281010213657, 67534065943448389, 36232000511672319, 4242740836044435,
  1563010217600728])) (.s 0 (.s 0 (.w [1707541557936127, 1522921276420862, 67360825064588067, 29378563302824038,
  36044903543597127, 4491712737092570]) (.w [67548909786277051, 1523510799237119, 45045958261165652,
  29480113142845752, 9854475573552023, 9917260462949301, 40524494840712549])) (.w [4368910009743963,
  45137494940844031, 9879067907530311, 31266950258806220, 9952933377135036, 1531097937106793, 40482231549833653])))
  (.w [1382407537741624, 36323328696254463, 4155192641367505, 1485583492018525, 31382192879252119, 67449197514638608,
  4378668233873175]))) (.s 4 (.s 5 (.w [1552716576849919, 30560172197995306, 40531366058255548, 40254152995843066,
  30998187762077016, 56547895725730798]) (.w [30458880288790725, 56291696807247871])) (.s 5 (.s 1 (.w
  [1769000749068420, 31401091065372039, 40198421940436604, 36242789469519871, 1603430848541513, 56328009153926390])
  (.w [9781049282265087, 45060987479297243, 31096461001979906, 39963333489366934, 1720844607451272,
  40262263041599972])) (.w [30874082368080529, 56192259724410879])))) (.s 5 (.s 5 (.s 1 (.w [1663632787324427,
  18319387359323677, 3976522151177202, 36166717008773119]) (.s 4 (.s 1 (.s 3 (.w [67260287598867428, 4105302162959398,
  36177228563954129, 18296629400436735, 36130135864626497]) (.w [4053350471131778, 36205955829989375])) (.s 4 (.s 5
  (.w [3763078763558849, 67102852806425184, 40500785712010786, 18269640107409731, 29284622311502703,
  36209597962256383]) (.s 2 (.w [18416966141449988, 36049962617798655, 18265663968282322, 29255436030818715,
  4175395774268839, 67264550456692775]) (.w [4280674114226990, 36130433125056511]))) (.w [55417948446226803,
  29425488372865520, 67316845568821125, 45198956744907983, 36142871350345727]))) (.w [67409340289419621,
  36085696745701375]))) (.s 4 (.s 1 (.w [3737721355022367, 4367191955650997, 28543942198795176, 67248330836298041,
  56521013743295731, 1755329193040586, 31486370940340774, 36148231469531135]) (.s 4 (.s 5 (.s 1 (.w
  [18403608587061453, 29238078441836270, 9828260294570947, 67464109717400376, 4234151461681755, 1686308461318344,
  36053536030588927, 67180710371474393]) (.s 2 (.w [4321562366273101, 45066920038236159, 18406924019094610,
  40255526031839659, 29177903598853053, 67398827331783545]) (.w [36052986274775039, 29294302765415355,
  40478521449210676, 18393557869963849, 67250531201120969]))) (.w [1799243444105391, 66034332234291966,
  9934992570832914, 45046647792599039, 4455840990096083, 67490017871308772])) (.w [31361782999947232,
  29113970028531218, 40231474296379980, 45053794618179583, 67489604621610306]))) (.w [45066507721375743,
  28196909503496962, 2132986959918914, 31495236408638134]))) (.s 3 (.s 1 (.w [39965392554411627, 67508365481538782,
  36247531113414655, 1581304554910244, 55908067227105120, 45156596577477379, 2012551914459656]) (.w
  [39990751329357276, 1801302021868470, 45089185148698623, 36355436744952349, 55934168123081510, 31057288751036937]))
  (.w [4489649640410821, 45060804004806655, 1790761612053085, 56255508957619875, 56142788914440331,
  31263858605862581])))) (.s 4 (.s 5 (.w [67109667529681430, 3421759283323251, 56685114397278628, 28770096130293759,
  66563009490564813, 4050888877596914]) (.s 4 (.s 0 (.w [56505139501989887]) (.w [40273461785453690,
  46193742310768776, 4375163840051615, 37067079592968191, 9447136222157081, 65800962255481969, 56536081728599642]))
  (.s 5 (.w [2373571065111862, 3853994650646591, 9399724905857023, 28772170239336640, 67465209208393611,
  56856296659883446, 56471630355699210]) (.s 0 (.w [2541528244427676, 9365846203826175, 56333389333442532]) (.w
  [9311763975634943, 30073292944054701, 36921624261956797, 56363389636501153]))))) (.s 5 (.w [28535212958810111,
  36386802621340886, 4043116740760013, 3088193953865455, 56543703257000162, 28987835296281932, 67076613018306675]) (.s
  5 (.s 0 (.w [9186941841157309, 28318278258866955, 56422350743239565, 28574932816363519, 2231480794084859,
  40208178796937515, 67441571315766004]) (.w [28422925333823487, 36991880617661555, 56473059256190211,
  9218641015780674, 66590548429258965, 67386114550191768])) (.s 2 (.s 0 (.w [31223656861541561, 40526830543625030,
  2841413461140037, 2331666898894245, 9086982567231487, 56268694248786305]) (.w [28514126428524572, 36825118315380735,
  9017690640244282, 56460547152677703, 9223509392098299, 2694905903791582, 31458196505558992])) (.w [2602339047201108,
  9119693038157823, 36603715496334903, 28274791708727098, 31186204498113858, 56322707568960358,
  9028451961005094]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.s 2 (.w [47308555115224204, 29682303009376198, 1739845798844862,
  30712315668600333, 4415707492494287, 1197230723694591, 67483422019273000]) (.w [4436186915186530, 47313453072953032,
  47158333076245143, 1520704846302771, 29452969051378811, 29602976188334079, 31363437732156072])) (.w
  [29543123550725976, 40414133533528746, 1519044033249279, 30803251699117693])) (.s 5 (.w [47413695711716308,
  29384310813360127, 1424293082981060, 31492972135528955]) (.w [29098575229091839, 30165122851180753,
  31095309272219786]))) (.s 4 (.s 5 (.s 5 (.w [47151045191646381, 37571828978995330, 31419575847219134,
  1193519871950847, 29330688878829733, 4020159712507320, 29770653077560228, 66978679185459328]) (.s 3 (.s 0 (.w
  [4247072019971303, 1302096645193727, 67482322072913890, 54092962414800002, 28969664732982101, 28992869613116754,
  37481006509851567, 67458199589414188]) (.w [30620509831504112, 37317218488287231, 29303413241665750,
  67303585090096890])) (.s 0 (.w [4072592888912972, 54204067823484927, 37487201592490824, 67366184946824495,
  29000009585478055, 67167036627737907]) (.w [29321581438013025, 3991227613660976, 37429780991180799,
  67113367608496030])))) (.s 5 (.s 1 (.s 1 (.s 1 (.s 2 (.w [54151772301688831, 56659282385907999, 67443907119109260])
  (.s 0 (.s 2 (.w [2198064733068925, 63079531841323007, 4309880016042973, 56494904974693095, 30964034226450937,
  31482661177304611]) (.s 0 (.s 2 (.s 0 (.s 1 (.w [56510948294818243, 46437549540527572, 31468297904826370,
  31277196527659142, 2227885435781119, 4418874229107729]) (.s 4 (.w [54063536493559807, 4336544880236415]) (.s 4 (.s 5
  (.w [67475650018642780, 4383821579419647]) (.w [2177318090432937, 30980045968482981, 67520802950831506,
  31264270353858277, 9411819533762559, 46456702460088546, 40509651868657950])) (.w [40469794326115856,
  2151898599373556, 63073588024867816, 9439513482887167, 31399716747117422])))) (.w [9418004286668799,
  56515869398054231, 31164628027757532, 4448693899246165, 46411725606404470, 31288391331934422])) (.s 1 (.s 0 (.w
  [56497951301077352, 31194114562856475, 31469947114275836, 9429411719806975, 2181771571034363, 4410833782903570]) (.w
  [9413606240157695, 56494915508086355, 67408446801828031, 31182771451703691, 46402299077618036, 4492536954738331]))
  (.s 4 (.w [56563001301401599, 4333589374069623]) (.s 4 (.w [9406940450914303, 56496349262640599, 4444295429292143])
  (.w [40483125768914807, 2188733180615966, 63099286686854631, 9388196865927142, 9444048968351743,
  31508705464845701]))))) (.w [3990334973811233, 56488646827573247, 30460733838921610, 31429200380122595]))) (.w
  [9478477426196479, 56597785026017372, 30515917357396167, 67548841611816181]))) (.s 2 (.w [54145243951398911,
  67491873916658241]) (.s 2 (.w [4255591460136331, 63084273485217791, 56473598842696850, 31457372275319972]) (.s 2 (.s
  4 (.w [46395498131836024, 9452432744513535, 40531779389456769, 63067282821559444, 67171570769577449,
  31160092737699922]) (.s 4 (.s 2 (.w [9439536293392927, 54054602961584127, 40522020472011118, 2164252223245411,
  31432839370674247]) (.w [9449131739917899, 63062695569522687, 4503325322902584, 31296911917972409, 2162945562341522,
  31415727455607551])) (.w [40521471018003415, 63083854255049326, 31370716970937328, 9438757568643071,
  2169616945823793]))) (.s 4 (.w [30831063040956426, 37217829019338779, 9529054961074175, 46350782727612470,
  4377226274999372]) (.w [2247333987286712, 9385637413126143, 4477349478435505, 31199536027084626])))))) (.s 5 (.w
  [54188468502265855, 31235958574868919, 4252498960793850, 37345193646027483, 4439278507884180, 29017639084899572,
  9420378677827922, 31516813795253409]) (.s 2 (.w [63076645623300095, 31412086157196488]) (.w [40395095290430878,
  4410347638451418, 9381348400771487, 9284979129347893, 63113273104400383, 31189366202779540])))) (.s 5 (.s 2 (.w
  [1283071547050945, 37853438193918707, 54140502307504127, 28894620473925672, 67513862986552329]) (.w
  [63053418440163327, 30939022597297575, 37288062498983854, 4472676398561786, 28977203740133210, 31375596276636580]))
  (.s 0 (.w [40399012204506955, 28790241113021391, 29002264620111959, 30700360311507894, 63213027422914697,
  54080853801697279, 9313140178645139, 31135147323040487]) (.w [31482385652627490, 9363182662014808,
  37226302620565503])))) (.s 1 (.s 1 (.s 0 (.s 4 (.w [9390613245040963, 4358739837892835, 56558603764232136,
  46369429000290303, 30807218289736532]) (.s 5 (.s 4 (.s 3 (.w [56146503769323415, 9291423010521087,
  40511301469365291, 31101895481016513]) (.s 0 (.s 1 (.s 0 (.w [40477628148742542, 56416082835275791,
  9408031670219647, 31324811706040728, 2211128093016343, 46462681330221055]) (.w [9411675969627767, 56435740536420735,
  40314144461985634, 31187922596837922, 2190922342715057, 46445295302606847])) (.w [46472626831183845,
  9391409849171967, 40418804026986971, 56434017726618573, 31157411109054064, 63095444967656024])) (.w
  [30187367052136187, 9339183046852607, 56470511696623006, 4380798136649192, 46367767159358881, 31248189927616740])))
  (.s 3 (.w [40295379016985433, 31267980390170623]) (.s 0 (.s 1 (.s 0 (.s 3 (.w [40369876869815519, 46503706857832447,
  2354158705903495, 56389791905352858, 31414835780706836]) (.s 4 (.w [40364928333673830, 31314984894867264,
  56423640170779861, 46472214541669157, 9365708764872703, 2219517862303227, 46498968570478525]) (.w
  [31251695670818730, 9353369494336917, 56351705008738100, 40407053082348516, 2207681909620735]))) (.w
  [9341656948015103, 56398429741537750, 46414420227771712, 2335156751488305, 31447888539243540])) (.s 4 (.s 3 (.w
  [40311258419680326, 63171217452180651, 9279328382615551, 46533850562782673, 56362754446763168, 2320250430228527,
  31314297830890273]) (.s 0 (.w [2213044053858199, 63115960880639135, 31331958442103134, 9350246882607103,
  40332354752939921, 40302736571106575, 2188242057435324, 46528626626575892]) (.w [9327500735807487,
  56381793216025457, 46414064867980344, 31338349637417752]))) (.s 2 (.w [67541006429454335]) (.w [63175782980473944,
  9312863487262719, 40267621176983391, 56304206508422396, 31040795083695943, 2253949058315702])))) (.w
  [9328600247435263, 56405778252555337, 46385821044479519, 31448644447704514])))) (.s 4 (.s 3 (.w [56327609124925649,
  63224598656712703, 30933537446450853]) (.w [9260765710049624, 56392113626361962, 63208008850449560,
  46460963343302655])) (.s 3 (.w [56296384917352800, 63247482242465791, 31145317925865320]) (.s 3 (.s 1 (.w
  [31133430478800840, 56345754900891286, 46539509705211903, 2321159712949102, 40266658671617157]) (.s 4 (.w
  [9299325750345727, 31178989072435050, 63196293097022530, 56309433054016837, 40256557381746617, 2300799976528213,
  46553032433416487]) (.s 0 (.w [40212370977216957, 63232795938701577, 56285103915284278, 9282283320115199,
  46586556503986857, 2334204916709969, 31054401072513620]) (.w [9245930716921855, 31304404463749780])))) (.s 4 (.s 0
  (.w [2347396313053679, 56335834180800253, 9298638555578367, 63194841110101323, 46503701809301425]) (.w
  [9319666715459583, 56348399881196117, 46475046085277249])) (.s 0 (.w [2306446258863981, 9286818805579775,
  56353003272874488, 63189110383920320, 46543328798434987]) (.w [9275342652964863, 2435219772970967,
  31365975515665179])))))))) (.w [37054916245585919, 56403297413748524, 46330674579979342, 31171980730430575])) (.s 3
  (.w [63240472855838719, 40502984902851095, 56298364581984959, 30921362146830691]) (.s 5 (.w [63123306148003839,
  63065182705017301, 9319445373371854, 40378877504978184, 30855801244579021, 31040313339694345]) (.w
  [30865010602871068, 63178006851485695, 2462977483666865, 40500991899763576, 9253618531293859, 63094132082365550,
  30618513369683552])))) (.w [40439419225537470, 30857040111807602, 9310357822986345, 63123031270096895,
  63387831414663049, 28734030133195789, 30244198120869721, 37147690247576157])))) (.s 5 (.w [3120071663552657,
  29097819314847743, 67299188981665559]) (.s 5 (.w [28744188887564287, 2324096778871673, 31454281044974299]) (.s 1 (.w
  [9227445177679871, 2373436593752844, 63287983697812414, 2254564127868109, 30965410705000921, 31128136576665703]) (.w
  [28765915697681720, 63369341857538858, 9223088524790145, 63172852890730495, 40072182432563081, 30802407822931289,
  31203246913447700])))))) (.s 3 (.s 4 (.s 5 (.s 2 (.w [9498384653998680, 40522296360403882, 67454422496743900,
  37195242562000912, 29206406815381576, 31063403903662418, 29433032922365951]) (.w [29340911159346682,
  9519021917470719, 36368384350709635, 28995370558580055, 36112439649263066, 66731972767794831, 40428288630743669]))
  (.w [30868243601239339, 29073578996207963, 9399724905857023, 30242757295829061, 40116853300485733])) (.s 5 (.s 5 (.s
  2 (.s 0 (.w [36051062129426431, 31383087194385259, 3965045406474785, 47561584049525737, 29236168966426092,
  29407641107452673, 3738823353127306]) (.w [29337375410749439, 64296683266110999, 9845407965499445,
  67484111016293541])) (.w [47411907821756195, 3756688346357465, 36091452648547062, 67434766808272390,
  29023749019027412, 28985497439957875, 36101914542211071])) (.s 2 (.w [31046706113649996, 29165782877339647,
  4382585440816811, 45129292367241917, 31358073392571570]) (.w [28861509434077575, 40183164752433125,
  45207382648684543, 31257811390583511, 40491096365313799, 29091743088003880, 31471871547745789]))) (.w
  [39931928932173335, 35547285949014, 9416707869055548, 39459004287986385, 28934747996553215, 30989537438182973])))
  (.s 4 (.s 5 (.s 2 (.w [37217387688213719, 29345690467434495, 4212985827798211, 9563388007664196, 31523412971587192,
  4332901385879852]) (.w [66438816650433670, 4420519737435465, 67194454704467160, 29048066413690879])) (.s 1 (.s 5 (.w
  [30128955632549427, 9304067394240511, 56407354451436066, 40492471348630199]) (.s 4 (.w [30033368201239167,
  9322647348983206, 37122467491217407, 46343642292828445, 63115208455014962, 40369600620069607, 40383551146568107])
  (.s 3 (.w [56274256521118502, 30878343043339352, 9160856004722687, 63291631317504804, 40185364428386803]) (.s 4 (.s
  0 (.s 1 (.w [46374598548183281, 46469426535486235, 63178111155338394, 9357668586094591, 56376923662578950,
  2397074204529884, 40373654902657784]) (.w [63098650458406077, 46440559577711555, 63263319599847592,
  40378465468901554, 30350095433246888, 9229712920412159])) (.w [56406467056102047, 9270532289593343])) (.s 1 (.s 3
  (.s 0 (.w [9326770855948340, 63217978372248596, 9282283320115199, 2451915092457147, 40279852836172813,
  56285739496208527]) (.w [56342077118835716, 9256650955292671])) (.s 5 (.w [2359210857243220, 63143732607106907,
  56369224286545076, 9285581854998527]) (.w [9285856732905471, 2427929157474740, 63197873211912550, 56315280039676571,
  46488451363340935, 46511493965325160]))) (.w [30597278656595048, 63248148698714364, 40143238693214066,
  9228544689307647])))))) (.s 5 (.w [30540516195642766, 30713074526206478, 40297857262516123, 28944897574567921,
  37195557364403996, 9265584487268351, 40425126416727676]) (.s 2 (.w [30315053360450769, 30599343247194177,
  63219909547596905, 9267135536722798, 28832189039175417, 40130525709882910, 9168277708210175, 40228931629270256,
  37051000435313120]) (.w [29920325679858390, 9123541328855039, 40163786844363074]))))) (.s 5 (.w [28731475784368127,
  47330271156861198, 64080745956221249, 3704256802888399, 29070234698197140, 444982194034855, 67242012989101063]) (.s
  1 (.s 5 (.w [31182356309432140, 4503600072376704, 9234454564306943]) (.s 1 (.s 0 (.w [40081048334319361,
  2368499842661834, 30766534644550660, 30992209824599881, 9198239400067071, 56145537700704379, 9128170374290458]) (.w
  [30978122303875662, 9148761376817151])) (.w [9214388477100031, 30783578445746292, 39919489100671111,
  2376947411226251, 9118423162844344]))) (.s 3 (.w [30884529167017327, 63449130042786122, 28692490839462352,
  39899216315760013, 28769754332482876, 9141820709666815]) (.w [28817175290726156, 9178310751813631]))))))))
theorem root27 : check ⟨true, true, false, true, true⟩ start tree27 = true := by decide +kernel

end Cover

namespace Cover

set_option maxRecDepth 100000 in
def tree23 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 4 (.s 5 (.s 1 (.s 2 (.w [10149410431437040, 18166159568507635,
  45660346801429204, 57368258102618490, 37802584318442023, 18027317771108351, 66298352714066287]) (.w
  [1350148101198115, 57281466982300871, 18196848720216063, 10117539527482242, 29691564792573302])) (.s 0 (.w
  [29696308821324111, 10117089378695156, 1421067785960031, 18101943045175053, 45671926311419903, 45618468960476469,
  29766186079626708]) (.s 1 (.w [18133590605937706, 18070517555332214, 45693923338301390, 29707435037343111,
  45622379568693247, 10121597699213294]) (.w [45740194845977992, 1356193383550341, 10098945581645823])))) (.s 0 (.s 0
  (.w [1545567260108826, 29742077220471913, 3787956851607454, 3619936061229835, 45777616866639871, 54620789861032802])
  (.w [1462915805689617, 29642838538475064, 29806459935319400, 57260847961928062, 45606917686427647,
  10073803329538445, 1586616156178931])) (.s 3 (.w [1428947803109957, 10018883871071943, 64894150867447277,
  29369541372161857, 45323587283845119, 30733551274763163]) (.s 1 (.s 0 (.w [45708740494705905, 29892904204887350,
  45472004564357423, 57234326204160904, 18035709140840152, 9964461565673471, 1610201953002759]) (.w
  [45545619913179135, 57208004729249604, 37597669384682042, 1576236788903300, 9972003785033363, 1588182671150374]))
  (.w [45535195124294377, 1420992364481205, 45779942761400980, 30381568097031100, 9988650821484543]))))) (.s 0 (.s 1
  (.s 5 (.s 3 (.w [29812296770793797, 45316504357560056, 27034242147942399]) (.s 4 (.s 2 (.w [30137888733103429,
  57539850416508114, 3128110964288524, 45661574518829693, 18048277211512831]) (.w [29977706676256787,
  18156235509465087, 30724410192923119, 57292601012167890, 10136615998273516, 3327948410325995])) (.w
  [57508033448760985, 1396382266991206, 27092928581074943, 45474132977401205, 30055290616621732, 45647925661976986,
  3177247602699747]))) (.s 0 (.w [1390356046658694, 3799982360526487, 3303213645998678, 45633924440784895,
  30754715670632195, 1645054409373097]) (.w [57307990410403316, 18134131532162054, 29802332671847691,
  1442221372412603, 45517376208240639, 30218978770080759, 3572038786937261, 1605294249975775]))) (.s 4 (.s 3 (.w
  [18107513400459263, 30462044192333779]) (.s 4 (.s 5 (.s 0 (.w [18102840476041215, 45657686280291059,
  54660576098878113, 29790519358593769]) (.w [45661961987293183, 57539711596126717, 18040890093528330,
  66368171276878316, 10153097579245606, 29750043232605803])) (.w [45619497187183778, 45728894757634047,
  54629717411572003, 29686335368410320, 18118968344129180, 3290976362443707, 29936131878739206])) (.s 0 (.w
  [29558652422536618, 45731162500366335, 18029100069372950, 3408694748938444, 54703456893840657, 45892483648524844,
  30073298389324794]) (.w [3210986967606147, 18037778778361946, 57525349042309070, 29788936206982098,
  45623822677704703, 29876136467233096])))) (.s 3 (.w [27093066020028415, 3454186560201145, 30698438429280516]) (.s 0
  (.w [30237190170025855, 54846532194252545, 27092472947304481, 29851261071551442, 54705590509785048,
  45641071266365439, 3404845789660905]) (.w [3023590193347203, 29981830975620558, 45597434398638079,
  27058504933427766]))))) (.s 3 (.w [10168873173835938, 64941969874722949, 30145175509889665, 45412785164648447,
  1337393873390409, 45217258299247859, 30784814579001876]) (.s 1 (.s 5 (.s 4 (.s 2 (.s 2 (.w [45586370562883583,
  10211255479766790, 18017250137702015, 57584243905394138, 66387344631569033, 18058842639340600]) (.w
  [1394666964086146, 57483433805036989, 27033881605575600, 45572420509106175, 10182906675356032])) (.w
  [45205815416402347, 1405604829369115, 57444813375093599, 45460920632636730, 10124303068561407])) (.w
  [10261897937562854, 66387275324126587, 27074473396941125, 3186935224438635, 45467417148653567, 57552769505360007]))
  (.w [1742255711342503, 10060554426589137, 64799993357036394, 57415467788582083, 18091983956407664,
  45513871514927103])) (.s 4 (.s 5 (.s 4 (.s 3 (.w [45587520826694314, 10141139340361727]) (.w [57505214151996421,
  18086355940885320, 29763371760741311, 66426102475111065, 10166519625316580, 57542941791174517, 45689449777987583]))
  (.s 3 (.w [45559152410044995, 10156807381057535]) (.w [57503839942424274, 66465272607786336, 57622243871722421,
  29813536993171789, 37988332946542007, 45627052493111295, 10165758594338838]))) (.w [9977757599489917,
  29887200795148795, 45692817032347647, 57367019793008334, 1492318737154945, 30626141051757233])) (.w
  [30007254164835530, 29881565730222741, 45626105164565312, 45566991670444031, 3196350193091933, 38042417365325472,
  10202185289367891])))))) (.s 0 (.s 1 (.w [45499095646199702, 30502448525286010, 45775523680392291, 3743974903207647,
  56864476408663938, 1907996271575039]) (.w [3865815265692229, 1864776987714687, 1745295795105429, 45784506536768336,
  29771957972511156, 45710890254729215, 30143117326005908])) (.s 1 (.s 3 (.w [64854057712673647, 1589618935857151,
  30618316538263753]) (.s 4 (.w [37473076708934692, 9813807774503550, 65235071297186589, 45924889626012137,
  30231487071471752, 45626296578867199, 1872568051022813]) (.w [37635329073179973, 65235687158250552,
  45690892886999039, 1695732765645323, 56993738671842050, 30607657173387616]))) (.s 2 (.w [1680191206195199,
  9867318874503793, 45696019927119428, 30636179442175366]) (.w [45790431156846334, 9811629449412607, 1941680387539536,
  45640469616539135, 30508702814557290]))))) (.s 5 (.s 0 (.s 1 (.s 0 (.w [3053769264729135, 31319314606842478,
  1380476869604244, 30531240092492505, 45495740077408000, 1789545432313084, 45338018373959679]) (.w
  [45581637086797934, 1978503329181643, 1468820822103881, 30978053216608877, 2985040030185615, 45302078087626751]))
  (.w [54954243452580363, 27085785796106461, 3219856988381238, 2319765310055455, 54755886931444471, 45398354074533887,
  66897242874442948, 31107796904209777])) (.s 1 (.w [2868901313156795, 57377053275483807, 67161881205444202,
  45573520567107406, 30934484991739007, 45280912488792063]) (.w [3207485975830993, 66825912093768894,
  10124521326917974, 38072381450914277, 45392100602150911, 31198025289731412]))) (.w [3535136736917719,
  45728826038157311, 64889086828564049, 2342067670433340, 30852439947285724]))) (.s 4 (.s 5 (.s 1 (.s 5 (.s 4 (.s 2
  (.s 0 (.w [57401245240955330, 18136169422258175, 18078957096743218, 66539971456056109, 45745265191273368,
  3362856739290717]) (.w [10160727588101109, 57371008637410684, 10039506247641769, 18116103335051263,
  45693041058642592, 66393668013699655])) (.w [18144140881559551, 10075069113819714, 3549018620519079,
  66489323992875835, 57263876607636469])) (.s 0 (.s 5 (.s 2 (.w [57555656169601108, 66499701741963257,
  18101947122843647, 57376158907660425, 45741450111844449, 3232086434770340]) (.w [3278056479260671])) (.s 0 (.w
  [1495735385387164, 45774249612279807, 3307203299305506]) (.w [3342792421296712, 66374150920928652,
  29653210408988033, 45653028455317503, 18069472989914372, 57452302745206164]))) (.s 2 (.w [66397861766697848,
  18086260578178390, 10134894432807523, 45704636782346239, 57484537971608276]) (.w [57404127696650239])))) (.s 0 (.s 4
  (.s 2 (.w [18230665190034960, 3585577335641753, 1494786057961471, 45672848720820448, 66463622724435374,
  1745268644396841, 57153171860956175]) (.w [18266392830672895, 18107872191928158, 10005149328825103,
  1817783642174473, 57087760050653459])) (.w [3488822123735511, 45828606718377983, 18058122198056978,
  1480375274751911, 45598445049804256, 57245597029457390])) (.s 2 (.s 5 (.s 4 (.w [66545536260869076,
  18190893200810253, 45674537651535871, 9956117988030689, 1631830913376967, 66757125412239352, 57255494606281245]) (.w
  [66396485024294847, 45693091910254591, 57376439379263298])) (.s 0 (.w [67141266576624897, 9911596325218525,
  45624166275088383, 1684792854989781, 31315672810201990, 57223543523609658]) (.w [1776434794622218,
  57215635907840888, 67523826821330258, 67260838383137034, 45614476828868607, 9905350230069685, 37622919358627313])))
  (.s 4 (.w [9949274561314815, 45714418292802414, 1686812077332023, 37578921474272534, 57131665905680909]) (.w
  [45715288301240319, 57255223429137018]))))) (.s 5 (.s 4 (.s 1 (.s 2 (.s 3 (.s 3 (.s 3 (.s 5 (.s 0 (.w
  [3349526859680976, 18105932852494335, 45757655249587263, 66420538873694262, 29665933139470296]) (.w
  [66415041452953874, 10094272657227775])) (.s 2 (.s 0 (.s 4 (.w [9974989730026075, 45789723840149459,
  66457988125486598, 18174652329230335]) (.s 1 (.s 0 (.w [18131152900456447]) (.w [10078352671361692,
  66590205195019240, 57402616441596116, 3408556832212680, 45760572192842436, 18160289958592511])) (.s 0 (.w
  [3350900605245318, 45820249579014442, 18142629053071359]) (.s 0 (.w [29582986705451984, 66377173501214763,
  3374333578050675, 45802836914601983, 18151071340219326]) (.w [45784420094836735, 29595008186926015,
  18169603422501646, 3416321523383297, 10067623981498496, 66586150555747409]))))) (.w [10107725662570277,
  1515752687759107, 57461029232883135, 45720510981472255, 66479430133832052])) (.s 1 (.s 0 (.s 4 (.w
  [10039168559195492, 18195886647541759]) (.s 5 (.w [57392516171343044, 18148057891733503, 10054682807389790,
  45761427107994252, 66578522033821067, 3377634390760552]) (.w [10044884792022007, 57346817204819229,
  66613088171415241, 3453155208127654, 45782409912818468, 18178294461497343]))) (.w [1535337770074155,
  57363586921998782, 45652307771951770, 66639751318170318, 10043970000257023])) (.s 4 (.w [18194443538530303,
  1523731249728094, 10014007158985270]) (.s 0 (.s 4 (.w [45859909403982626, 18178706778357759, 10011427624122949,
  66664352392714921, 3452329474019454, 29569649368746542]) (.s 0 (.w [18191694759460863, 3438038161175214]) (.w
  [10072505633475988, 10031413666221780, 3395636716434691, 66606628400504178, 45825033305587711, 18153529179779432,
  3448275788557204]))) (.w [45741511041847012, 10048368046768127])))))) (.s 2 (.s 0 (.s 0 (.w [66666140020068496,
  45886880834650111, 29521139482129864, 18232360176789698, 1542558531002325, 3421408673715987]) (.s 1 (.w
  [18194443538530303, 3448553203219154, 45776652243913566, 66643808849642168, 57381931572190814]) (.s 4 (.w
  [18214921942597631, 66469122942267387]) (.s 0 (.w [3489712657047378, 3398248124986736, 45833004764889087,
  29580166441053903, 18178669198887854, 66508222960653764]) (.w [29613424132703496, 3368561408243271,
  45785931923324927, 66594467451479117]))))) (.w [45768820773617663, 66429542657825063])) (.s 1 (.s 0 (.s 4 (.w
  [57328399694845458, 66561412008762871, 45818339883185713, 18192519393181695, 9989708799253177, 3391171101803679])
  (.s 5 (.w [66435921829496184, 3319700482162687]) (.s 0 (.w [18190663967309823, 9984692446156606, 3415362200988949])
  (.w [57341046912125568, 66625458363734723, 3451505372790340, 18190251650449407, 45791587494571907])))) (.w
  [57324206945206271, 66417011910684265])) (.s 4 (.w [3562487526968498, 18187846468763647, 29574945715741455,
  9980686515663387, 66482935899914472]) (.s 0 (.s 5 (.w [66327699091649268, 10049604997349375, 3353243780762804]) (.s
  4 (.s 0 (.w [18214921942597631, 3464632553585287]) (.w [66647448414442992, 18215225091367784, 10021950083935841,
  45839670554132479, 18197012628751498, 3533969518358107, 3462363117481690])) (.s 0 (.w [3438791335346175]) (.w
  [18186629888066312, 10011423737569010, 66544094092257895, 45801874841927679, 3435907934098399])))) (.w
  [57343108496395577, 66901228668384762, 45745536843540147, 10052903532232703])))))) (.w [3498709530404441,
  66505884951379967])) (.w [3477878660802192, 54567937452802047, 66604829527351915])) (.w [57386400002351901,
  18229106711714666, 9980473203752959, 1668789674664789, 66473999970429502, 3474666770700349])) (.s 0 (.s 0 (.s 3 (.s
  3 (.s 1 (.w [45949965314293759, 18207888892246109, 66786810584445136, 3562350537838472, 29503411450219436]) (.w
  [54596112438263807, 66634528746762685, 45852884669010703, 29554067752198810])) (.w [29389419141376383,
  66684359589592780, 54532821800189951, 45733318729595077, 3504154685368065])) (.w [66711483985050960,
  3567915232133119])) (.s 3 (.s 3 (.s 4 (.w [66611716400415363, 45889492174766079, 18212987530677934,
  3601245436655442, 29547266353082322]) (.s 3 (.w [66485887758383905, 1547841336291511, 45786550398615551,
  29641678327959537]) (.w [66750321008569044, 18200022509068758, 10009833275176782, 45885369006161919,
  3537955169481129, 29602158699477563]))) (.w [45888186504708095, 37824321614856545, 66666833671328674,
  29423786238944488, 54530792568839451, 3503326584971324])) (.w [66696092377843681, 3568464987947007]))) (.s 2 (.w
  [67105600541463061, 29782064670340757, 3530327733337856, 45762429862281215, 10048074242093599, 66821515496733896])
  (.w [3625779848913556, 9953122852012031])))) (.s 0 (.s 1 (.s 3 (.s 5 (.s 1 (.s 4 (.s 3 (.w [57453399874099230,
  45675087407349759, 66433456293104906, 10125343870097571, 29690115332056397, 3360728490784441, 18106525895881313,
  3284241583152777]) (.w [3323342614429695])) (.w [45631244381192191, 3224941892859221])) (.s 0 (.w
  [18091089445519359, 3291049372577080]) (.w [66575842483168736, 29742891517135284, 45715082142810111,
  10129814872408133, 18092541706582697, 3371173574211289, 3286028671083416]))) (.s 1 (.s 3 (.s 0 (.w
  [45746212065771519, 1586735723155518, 3310222165030713]) (.w [45671581929671255, 45715838057054207,
  29652935775897070, 66512277270977145, 10118427108092874, 57436014625809499, 18105160447237618, 3304655811064640]))
  (.w [57398637421103799, 66676007866947607, 3343683579543551])) (.s 0 (.w [45771638272163839, 3351109864586442]) (.s
  0 (.w [29687916365837907, 45755489195130879, 3346298162530834]) (.w [18101058177552858, 66683731470671659,
  66309690914036697, 10106940826929124, 45740233471295487, 3348702941828493]))))) (.w [3403057207443455])) (.s 3 (.s 3
  (.s 0 (.w [54647877410563144, 29694860347976978, 45731780975656959, 3353582070304528]) (.w [66949400684978806,
  38064131615551906, 67535027870504102, 45791910517800959, 29741108184313015, 3349389309498169])) (.w
  [45896089244532735, 66505816901731588, 29636309333299027, 37819848971219415, 3380383154234996])) (.w
  [66895767103856569, 3446694075170815]))) (.s 1 (.s 5 (.s 1 (.s 3 (.s 1 (.w [10144179612358815, 66474137650232066,
  45643682606481407, 66369752719545441, 29712930445277364, 57518753593631377, 3269261698960290]) (.w
  [45662099426246655, 10145763987407097, 66522172519583573, 66400401343424119, 29692589007716089, 57545210079316329,
  3281631564336031])) (.w [66495293496991592, 3372683198726143])) (.w [10125153491513536, 66606149266918194,
  29637957469373903, 45626296578867199, 18093702803137478, 3332760821440860])) (.s 3 (.s 1 (.w [10130924051686454,
  3250570250862798, 66365629656862890, 66627037506739327, 29647781801904704, 45705392696590335, 57432647899893975])
  (.w [66554127332270214, 10073427220681255, 45674194054152191, 66844328546987437, 57418696816195014,
  45767960805515382, 3364852558836280])) (.w [66693263411077521, 3445250966159359]))) (.s 2 (.s 3 (.w
  [45748899188760741, 10039116483380240, 3406014289247521, 29871538778784299, 66908789151929521, 45680928562872319,
  67054816526368412]) (.w [66960258131558399])) (.w [31141605711111177, 10006311727005695, 3426358537300490]))))) (.s
  0 (.s 4 (.s 5 (.s 1 (.s 3 (.s 2 (.s 3 (.s 4 (.s 5 (.s 1 (.w [57256865104769577, 45872939573057783,
  66569314149351872, 18242341013815295, 1602272500736511]) (.s 2 (.w [66660917675419158, 45908362260203830,
  3574787616066391, 18223992913526783]) (.s 1 (.s 0 (.w [18246258023989247]) (.s 2 (.s 3 (.w [9992964444854002,
  1580960281788415]) (.w [45865440357908479, 57210752045891844, 18265691526231264, 3591900328637731,
  18279543377525788, 9963465438475778, 66791484386988985])) (.s 3 (.w [9981437100027319, 18261857345208319]) (.w
  [66793820754811548, 45879527850639359, 57209240594752135, 3601177485794987, 18264293069442996, 18271736077321402,
  9951375924421147])))) (.s 0 (.w [3609353431446254, 45939320714460263, 18252167898988543]) (.s 3 (.w
  [18171972269637631, 45907258533889756, 1591899311572258, 9971950180637702]) (.s 2 (.s 0 (.w [9929593956900695,
  45918037018925617, 18273539656253439, 66833814395473583, 3587708754023627, 45879781730936724, 66774304285553296])
  (.w [9957143091115800, 18245756491518023, 45856438106456063, 66687169832551396])) (.s 0 (.w [3610042486549564,
  18271028626089847, 18285050924435074, 66804747034732969, 9932342414887651, 57195014435702491, 45884956689301503])
  (.w [57208418925050117, 9946250904338431])))))))) (.s 1 (.w [66669025571978113, 57206768589759528,
  18265018441138175, 45852277474782116, 1642946960490947]) (.s 0 (.w [45923538498663064, 66437234284507510,
  3654571443912286, 18270378560323583]) (.s 1 (.s 2 (.w [66745718096771830, 1598140150972415]) (.s 0 (.w
  [9956084263392713, 57191032005368327, 45892548577240424, 18269828804509695, 66726406193459742]) (.w
  [9931310442229246, 45863791090466815, 3582347232748732, 57184983348566741, 18293321489983316, 66770455796934456])))
  (.s 4 (.s 2 (.w [66729569079515907, 1600339174227967]) (.w [9912890325647445, 18302058239098879, 45932969531291746,
  3630175850403034, 66765507517942196, 1637586899223813])) (.s 0 (.s 2 (.w [45908183872438271, 1592599346806136]) (.s
  2 (.w [66752863592404166, 3641857815928570, 45895127171858431, 18282936745201049]) (.s 1 (.w [9934937968421243,
  9922758727947510, 57189655003119286, 66805983464087362, 3635742831784935, 45903510948020223, 18296415482023855]) (.w
  [9906027803543831, 45902054005663875, 3632788449428080, 57166702112633253, 66792926941589463, 45871175923158550,
  18299584337936383])))) (.w [66750664017416889, 57203261575338185, 9917791190453737, 45848191769247743]))))))) (.s 1
  (.s 2 (.w [57343107327080334, 3472807705956577, 66577834842098486, 45830641586851823, 18208668470214655]) (.w
  [45794611680478987, 57330326178045846, 66688198035171426, 3435217927266260, 45864830895782882, 18232789006548991]))
  (.s 0 (.w [45857989398887708, 3527509674030142, 18226947851026431]) (.s 3 (.w [9977417432241243, 18212295751363296,
  45879537199284927, 3506344256553244, 66641193982730194, 45781671315767295]) (.s 5 (.s 0 (.s 1 (.s 2 (.w
  [18202900480297985, 3519812265011548, 45843037808492543]) (.w [57258992891920521, 45839876712562687,
  66706821543227678, 9981378558864869, 9968670658790103, 18247271908055635, 3518026939248995])) (.w
  [29671489769450605, 18234129748692776, 9965315748582102, 3528334891447176, 66689229206864341, 45846130184945663]))
  (.s 3 (.s 2 (.w [45820154222739455]) (.s 1 (.w [3530258385004070, 66683388135503293, 18200463896067448,
  9991916813319260, 45839876712562687, 57277960125154904]) (.w [9966770464031773, 66651433755096146,
  57246623404613586, 18212197677291385, 3512803652318564, 45800912769253375]))) (.s 1 (.w [57244974255452646,
  9967995349704546, 66674798458652837, 3557540461584675, 18242044259165769, 45825376902971391]) (.w [3531495939818198,
  9963462791305879, 66663115834702903, 18218658421342861, 45840289029423103])))) (.w [3567504001237565,
  18270529154189982, 9941939007024373, 57213088443539072, 45829087754715135])))))) (.s 4 (.s 1 (.w [18278350019624959,
  3631206359805361, 45860124827607588, 66538459625705300, 18201207078513446, 57168081137173798]) (.s 0 (.w
  [45978469636040818, 18343908400431103, 3858049231081053, 29376549092725301, 66833746327105737, 3642408719629092])
  (.s 5 (.w [3609421796081663, 66678164026566929]) (.s 4 (.s 2 (.w [45947216535224319, 1725485797068148,
  66727715564506784]) (.s 3 (.s 5 (.s 1 (.w [18330339290520535, 45918354354995199, 57161412458838521,
  9897768111412962, 18298941139239045, 3674981874925672, 66833197076356201]) (.s 0 (.s 2 (.w [3683364499478794,
  45945257982820044, 18301989519622143, 66759255241267797]) (.s 1 (.w [66886110844873380, 3697040873579544,
  18318344755085311, 45929756078323332, 57139352669638656, 9899968475092949]) (.w [18314150472620956,
  9892759255497265, 57140176484129631, 45921378011971583, 3671202799996835, 66844260863424616]))) (.w
  [9895948247367679, 57143754142261177, 66759395010682825]))) (.s 0 (.s 3 (.s 1 (.w [57136199790870673,
  1661362069569535]) (.s 2 (.w [66841719767270504, 3680410246077630, 1643013969281023]) (.s 0 (.s 4 (.s 5 (.s 2 (.w
  [66837457782982020, 45955020053183515, 3686800454541213, 18327621884444671]) (.s 1 (.w [57104376210633020,
  66842267515432613, 18327140848107519]) (.w [9880658641905137, 45954265468672767, 3703294209065454,
  66865289002860139, 18330508102467583]))) (.s 2 (.w [66876629139270665, 45955638037323530, 3706798885378252,
  1674418770149375]) (.s 1 (.w [57104384986292499, 1687819068112895]) (.s 3 (.w [9868324209030245, 18339441634443263])
  (.s 1 (.w [57089945821693154, 66795400715995268, 45964753354036596, 18339716512350207]) (.s 1 (.w
  [57103205549676590, 45955875189293055, 9875249434099625, 66885423455338816, 1672243147483347, 18337531656507444,
  3715183607101742]) (.w [57103823854363889, 45955256714002431, 9874563654964850, 66884804974179812, 1671694787328813,
  18332441842717923, 3718276045025319]))))))) (.s 5 (.s 1 (.w [1655658353000447, 45897193095012512, 3673473072375294])
  (.w [3710166582733245, 66865494665814390, 45948522205282303, 18334627760123145, 9878590795199393])) (.w
  [9878713770936267, 3710303858235752, 66876901547526337, 45947422693654527, 18332276054126973]))) (.s 4 (.s 5 (.s 2
  (.w [1670123757553274, 9881173559869439, 66817394111041969]) (.s 1 (.w [18331882492002303, 66876766165156417,
  57113515577297565, 9884464197053350]) (.w [45949661454920437, 18331882492002303, 66877314896997784,
  3703981406608358, 9881964019658211]))) (.s 2 (.w [66867764613824718, 45956052523080072, 3705699030304472,
  1665279079743487]) (.s 1 (.w [57112012835073239, 1678335780323327]) (.w [18330835068944800, 66877726909437473,
  57100801984974172, 3703018872850811, 45952233057026047, 9873317087396587])))) (.s 5 (.s 1 (.w [18314221586481151,
  45904437110067133, 9900556363292848, 66783443456229434, 57131590636068359]) (.s 1 (.w [3705974274470075,
  57119286542362116, 9878640423637287, 18330844233896196, 9892677325367272, 45949552997433343, 66857729516186738]) (.w
  [18331801769020332, 3706867620508824, 66865013758704577, 57108634856248422, 45952095618072575, 9890008438900656])))
  (.w [45948865802665983, 57105199842457025, 18331973830523226, 3704461678330222, 9880990690794139])))))) (.w
  [1693041748344831, 57096272809295324, 9843726859120733, 3734872107585048, 66899886545655496])) (.w
  [57115924358211941, 9871957789862515, 45903510948020223, 66805709949674415]))) (.w [57090308504152482,
  3769940977683844, 66790658462973951]))) (.s 1 (.w [18304738298691583, 57177701030159256, 3648936045592489,
  45893449393991486, 66790522181752505]) (.s 0 (.s 5 (.s 2 (.w [45920553378250751, 1741286056029684,
  66759532518476467]) (.s 1 (.s 0 (.w [45936221418946559, 66644286548627418, 9917748023546694, 18294132775114609,
  3637874083636822]) (.w [3667835184666124, 18303552450269124, 45916292770693119, 9904844298025711, 57152340694924555,
  66812306084431531])) (.w [57144780443676632, 9906150907653960, 66804403106937867, 18305661649816286,
  45916155331739647, 3661650589472119]))) (.w [3670239588358570, 18308326624159197, 9902634017951342,
  57145881719882860, 45961991222722559])) (.w [57137020453136976, 9873336151744666, 45889835772149759,
  66816980100198614]))))))) (.w [9940341732540529, 57211646296326715, 66799386781302448, 45889079857905663,
  3561870644950677]))) (.s 3 (.s 4 (.w [57160039746074642, 18275804807561114, 9909760862191615, 3594168131474863,
  45848899587854693]) (.w [57149319174570091, 18318138596655103, 45675380087215812, 9912773799791699,
  45823094806469157, 3565718728789797])) (.w [9883991058415615, 57119840661189777, 18344558716576691,
  3686252638590325]))) (.w [66661878163570687, 3641238088197031])) (.s 0 (.s 3 (.s 3 (.s 4 (.w [46013808656954329,
  18290704472724530, 45985149686382591, 3656083103802817, 29475649979862024]) (.w [54561341972386423,
  18220288344352310, 1647416763258677, 29568762000121023, 45859599202385919, 3626259737628016])) (.s 1 (.s 4 (.s 3 (.s
  1 (.s 3 (.w [46015386256146431, 66842267251138039, 29378065213096871, 3737516602567232, 18331667952338267]) (.w
  [46019028388413439, 66744204726095834, 18349112782086795, 3651275151717476])) (.s 5 (.w [66726819300960488,
  29502313702837375, 54523753125463437, 57317610057515329, 18283548430902037, 46015661134053375, 3635262150082693])
  (.s 3 (.s 1 (.w [18319444868305233, 3743426244320080, 46001573641322495, 66907688211921236, 29378474672858175,
  9882775061761496, 18337144752490831]) (.w [66913048390527970, 18323381843262029, 46033047161667583,
  18342987921252997, 29399025908418708, 46056810294609504, 9876126663064773, 3706456251835086])) (.w
  [18346142112529625, 66918477126182331, 46035383623876607, 3754626728751610, 29379023738897049, 9866696711904456,
  3701575522235428])))) (.w [46061084708175871, 3669623779687455])) (.w [45950102753247231, 3606676697107492])) (.s 2
  (.w [29391535001892681, 46042736607887359, 66879031839001463, 18336426200174592, 3689068948004227]) (.w
  [29417914637484031, 3679881822248922])))) (.w [66900595224119363, 3701918211768319])) (.s 3 (.s 3 (.s 4 (.s 5 (.s 1
  (.s 4 (.s 0 (.w [66766334138181249, 45901380644241407, 18283776360085588, 3688381356855508, 29423298617735296]) (.w
  [66684969703131572, 9926597133991935])) (.s 3 (.w [18202389922524823, 29480596350683065, 66483894858344304,
  45884956689301503, 9950122372141256]) (.s 0 (.w [66872641258206473, 3641927565350081, 9943527296593152,
  66776021455113779, 29397577333868426, 45916979965460479, 18282370635548700, 29446778528658279]) (.w
  [3623303854627121, 66482865082364120, 45916976271143963, 9928933596200959])))) (.w [66784408947810801,
  45976484628145177, 54550207827804159, 29527569164851436])) (.s 4 (.s 0 (.s 0 (.s 1 (.s 5 (.s 2 (.w
  [9910545502225516, 45941993854992383, 3674087911098807, 66810931197699566, 18293584130489146, 29409192181241018])
  (.w [29463200772653055])) (.w [18310756728410751, 29358821381374906, 66698299845411977, 3677317591203283,
  45952301776502783, 9890066553057817])) (.w [45971886827372543, 66502380283649192, 1703286247691707,
  29494281762084857])) (.w [29381360106388071, 66763308759090097, 45943503380436570, 9890381969752063])) (.w
  [66551652822637464, 45934964908386254, 9890107091845119])) (.s 1 (.s 0 (.s 0 (.w [45915468136972287,
  29423004530097580, 18285196655631079, 66801310328550688, 45982549696050920, 3669690170861178, 9905394579169904,
  66879787738411641]) (.w [3624609901977718, 66759803889417939, 18264217086903861, 29471036889099661,
  45915468136972287, 9908839968338107])) (.w [66548285533045003, 45907548853947202, 9908455192133631])) (.w
  [29426927930381151, 45950102753247231, 9894609098310788])))) (.s 3 (.w [66566564408093772, 18216864047665606,
  45797064478556159, 9931204090179209, 29673973799541889]) (.s 0 (.w [45922821120983039, 66816840691838147,
  18242622624826663, 3573757892807882, 9980085426324125, 29521272573115104]) (.w [37751800613772049, 3500571524632208,
  66923356434525678, 29561127751424999, 45844412198027263, 9922657612136865])))) (.s 1 (.s 5 (.w [45951683301212159,
  66951877440057426, 66838284312108927, 29423364021844250, 46014569956438691, 3605443786885099]) (.s 4 (.s 3 (.s 5 (.s
  0 (.s 4 (.s 2 (.s 1 (.s 2 (.w [66748739582164991]) (.s 2 (.w [29427472863796067, 18280721397427219,
  3667009530367456, 45961647625338879, 66793889456995973]) (.w [18316818112425587, 29378194930225542,
  9895785535358921, 45978209019232255, 3694361076191268, 66872435548319575]))) (.w [18310339836335265,
  29394969300134649, 66887347724757837, 45960273235804159, 3723016646978586, 9900509230998623, 66820345313352771]))
  (.w [57117776553541224, 9871552833126399, 3699103394075853])) (.w [18281949754942044, 66773547853514032,
  45971818107895807, 29442311045855393, 9902854906017152, 3662887280332971])) (.w [3674293841420187,
  66523134801823016, 57199138648335261, 45954981836095487, 9881578189932161])) (.s 2 (.s 1 (.s 3 (.s 0 (.s 4 (.s 2 (.w
  [45979995725627391]) (.s 0 (.s 2 (.w [1656692796611337, 66806326855412535, 45977796702371839]) (.s 5 (.w
  [66883567979880236, 9879015607715115, 18338670868253882, 45968175975628799, 3728444919753698, 3709478172436821]) (.s
  4 (.s 1 (.s 0 (.w [9858327550191742, 45981576273592319, 66873740900267523, 3728926663147730, 18337995176537698]) (.w
  [18339249675038581, 3719925105937100, 45961991222722559, 66883293090482042, 9872844018523354, 1672239591709377]))
  (.w [18338110578236627, 66913323408651298, 1695863494467481, 3773250781263945, 45987005112254463,
  9870910733129681])) (.w [9877899817056035, 18332038028327704, 57119698565761627, 3700819837519411,
  45954363360804863])))) (.w [9873333524585396, 1668580411275697, 18331951735946017, 3704943120689128,
  45949415558479871, 66885766976592316]))) (.w [18316014746174775, 9897830336796697, 3670927042615274,
  45942612330283007])) (.w [9922327392111126, 57191787698719966, 45885506445115391, 66870580425098647])) (.s 0 (.s 0
  (.s 0 (.w [45958644597916435, 66867281891188882, 9859040854895424, 3731952130313948, 1685095924023326,
  45991403158765567]) (.w [45966251830280191, 66897105919563545, 9859233286205207, 1685502126220132,
  3740060191616164])) (.w [9854645705263879, 45970168840454143, 3697529373690490, 66875809907405863])) (.w
  [3654159056052282, 45908664908775423, 66861442081887155]))) (.s 3 (.s 0 (.w [29371739710638218, 18331995970090159,
  3733531290838944, 46002985573958871, 45999168459636735, 66883155599594831, 9877377406651897]) (.w [9877119110742015,
  57129802251407165, 45888522371710275, 66914354833193085])) (.w [29341979870777617, 9841434325954047,
  46021364850622463, 3716901311070939, 1688104452559730, 66912773734812350]))) (.w [57100940542088397,
  9855541195046911, 3722536607572518]))) (.w [66804259888515603, 3702880284442623])) (.w [57185668742002165,
  66433798729260448, 45918423074471935, 9899143671386654, 3633269477287636]))) (.s 2 (.w [46001779799752703,
  9880999515352468, 45976798522488381, 29454757274704457, 3717175716534627, 66950844327718800]) (.w [9840835227025407,
  3683229509594351])))) (.w [66872836198031758, 3705422905081855])))) (.s 3 (.s 1 (.s 3 (.s 0 (.w [3656703916773444,
  66607246452411126, 45867914259070975, 29412354922252811, 1788324813145636]) (.s 2 (.w [3708378221499656,
  18344713498067358, 57114683429283771, 9861954041601389, 45898219548311551]) (.w [3755657513720271,
  45890729125347327, 57110629767242877, 18310145749018798, 45787375688309617, 9856742229307627, 18358827230031473])))
  (.s 0 (.w [1737806755011233, 45942955927666687, 54448090721208476, 66701323529296450, 9815091866848065,
  3680068621778649]) (.s 0 (.s 3 (.s 0 (.s 3 (.s 2 (.s 4 (.s 2 (.w [45932648006156287]) (.s 2 (.w [1693602664865704,
  45924745266331647]) (.w [57088647749688997, 9860104674391426, 3733736197123594, 45967351341907967,
  1685406220762325]))) (.w [57126639914491855, 45874648767791103])) (.w [1710250746749100, 3671408854742353,
  9863014133722770, 45908390030868479, 57077028058898815])) (.s 2 (.s 4 (.s 2 (.w [45951477142781951]) (.s 2 (.w
  [1688449811542277, 45944330317201407]) (.w [1686407554381229, 9857302928590837, 3728033592678522, 66902946569581565,
  45967420061384703, 57085135064409687]))) (.w [57120180442070897, 45891210161684479])) (.w [3747275039186974,
  45978552616615935, 57027978150138061]))) (.s 2 (.s 3 (.w [1714077183208212, 66893875237889476, 9858670848531677,
  57093038902120954, 45954913116618751]) (.w [57087060721071235, 1687825490817544, 9861557250656412,
  66900335025355251, 45956974700920831])) (.w [9872446186323967, 45951605978205144, 57036556396206168]))) (.w
  [3783145820133026, 66637209164479357, 46013599549751295, 57054352610845957])) (.w [1685621602347455,
  9842782088636488, 29293946138952496, 45953882324467711, 57074278582571285])))) (.s 3 (.s 0 (.s 1 (.w
  [9913095652014191, 45933197761970175, 46020480057560468, 29410286975303862, 18337145140726016, 54462319941770953,
  3775037004472665]) (.w [54480485200873309, 3711265501880548, 29481897438741181, 46034101316556607,
  18434412729238066, 9892008129408121, 18342778374946520, 45930655141330943])) (.s 1 (.w [45960341955280895,
  9877505488108285, 3639728424024643, 57162716243528714, 18331298603252156, 45835905305491553]) (.w [3575406548496153,
  46037656391002764, 54524370096009749, 45905572532322303, 9852301432002088]))) (.s 0 (.s 1 (.s 3 (.s 2 (.w
  [46001642360799231, 9866286080452450, 18350393382666130, 3727895654394527]) (.w [1720199065736936, 9854003071155993,
  45983362979987455, 3753047694555279])) (.w [9833774579491029, 46035864660213759, 56983153054647119,
  3748581087307159])) (.s 2 (.w [66793751030713034, 18317665410459928, 46011331807019007, 3785757103236741,
  29361298588940140, 54442525254697919]) (.w [29416960109519495, 46008651747426303, 3792560734903185]))) (.s 1 (.s 3
  (.s 3 (.s 0 (.s 4 (.s 0 (.s 0 (.w [45995292134644142, 9859252046790655, 3730506656078768, 3761499156486253,
  1684409367393793, 45973317431809615]) (.s 0 (.w [9857819227150017, 9861298346236423, 1684406758106397,
  45977266828655104, 3740196987476345, 45969275487256575]) (.s 4 (.s 2 (.w [1687151316672893, 9857998143712780,
  3733187117588099, 45972299144232959]) (.w [1709074917902369, 9850434887222154, 3690581535725302, 45951820740165631,
  9795223327486974])) (.w [9879429014298438, 57113584147411432, 45912925516333055])))) (.w [9867745310881800,
  66871129087666171, 57097229083987070, 3745830183234191, 45955531591909375])) (.w [3612172284968613,
  9886011622868807, 18251138931324377, 45867776820117503])) (.w [9867266517038167, 57103344784037229,
  45877466266337279])) (.s 0 (.s 2 (.s 0 (.s 1 (.s 4 (.s 5 (.s 5 (.s 4 (.s 0 (.w [1685099736870737, 66897792955681414,
  9857326720053973, 3732226622164149, 45966271429185088, 45998824862253055]) (.w [1684956198269474, 45968107256152063,
  66896899518537521, 9857314426230297, 3757377243034101, 57074068133096181, 45993673667320865])) (.w
  [3707759851617823, 45965152318652415])) (.w [45975735118069759])) (.w [45977659263418367])) (.w
  [45916911245983743])) (.w [18342676530992343, 9856527722630631, 57083207917443441, 3778129274277277,
  45954500799758335])) (.w [9837168189797528, 66919026810544414, 57074208196230571, 3792009765297542,
  45941031782318079])) (.w [57083621441229720, 9851604385057991, 1711742508558060, 45987761026498559,
  3755108805272721])) (.w [9860600350640503, 3609560827238840, 1692567776272298, 57069602214238265, 45985699442196479,
  66988020818611642, 66814092126112006]))) (.w [3808297555010913, 18396626250658555, 9775236482186526,
  67149168554079666, 46035864660213759, 57056271644396893])) (.s 2 (.w [3825751726838390, 9835224123251095,
  67008636989069151, 29363081263254419, 45970237559930879]) (.w [45991540597719039, 9772311716162224,
  29425474384403059, 1867384141890347, 46145338055422020, 3799639052529309])))))) (.w [56990302031194764,
  46064726840442879, 67084641273146722, 9787788325846573, 37539197103551594, 3901069480707695]))) (.s 1 (.s 3 (.w
  [45728571559401079, 45809640142798847, 57322902215829289, 30068138398550280, 18235141334906521, 10054981645720824,
  3412405738894213]) (.w [45916911245983743, 57211508459067335, 3519677484685638])) (.s 3 (.s 0 (.w
  [54732876207968883, 45863172615176191, 29665240169506497, 30404177105234202, 3493700773614535]) (.w
  [67266678863410516, 29744201951571323, 45842488052678655, 45778614792812989, 10059235654406770, 31416277085366350,
  3492326633703476])) (.w [45955325433479167, 3578296171270327])))) (.s 2 (.s 5 (.s 4 (.s 1 (.s 3 (.s 1 (.w
  [1566745668442200, 57246074703355070, 9987812396181309, 57314107514820338, 45800156855009279, 66655007669852378])
  (.w [45697558676242431, 9861866174520197, 1714963280008225, 57156603356376153, 9971108018768370,
  66731080207543395])) (.w [66789009195532287])) (.w [3460987854266278, 57258581332208734, 31273821699945116,
  45663313928201901, 67217820313333387, 10026377814212607])) (.s 1 (.w [57334311213334087, 45742088897167359,
  3489713385603704, 66753344499012129, 10017748607934818, 67195278993906312]) (.w [56974081312744445,
  10026652692119551, 66407959928813583, 3430202348550793, 45768657479996754, 67352922562084365]))) (.s 1 (.s 4 (.w
  [57091526630458127, 67338491530250081, 45804794037819405, 45782755296093318, 9916220493004799, 57122038057439138,
  1666128028148776]) (.w [1606276953911014, 45712333363740671, 57245529433590385, 10027591794359821,
  31516540115934165])) (.w [45796084227397955, 9420893862172179, 57232536299178629, 9904744340389887,
  66484307488944838, 31500871852293606]))) (.s 5 (.s 4 (.s 1 (.w [45804783794609018, 1651264269073704,
  67379035034926944, 9980473203752959, 57159424079041958]) (.w [57102522346595571, 3550804358002488,
  45727251443780600, 31373877669298573, 9975525401427967])) (.w [57318441179286515, 31103811112400941,
  45701568967695372, 9946319623815167, 57227178198250458, 29764610306673114])) (.s 1 (.s 4 (.s 1 (.w
  [9886671118008319, 45845765755161887, 67506853245363625, 45733159068047461, 1772766777489176, 37498984540493898,
  57066517469271290]) (.w [45894484219764580, 45847725241602394, 1684526452614323, 9876981671788543,
  67454008010627172, 57060606503712127])) (.w [9969890404335615, 45902311775213470, 31019698992490382,
  57195920310994938])) (.w [9836231022084095, 31363707450513935, 45748783969235584, 57017652800457347,
  57163404245116532]))))))) (.s 0 (.s 1 (.s 0 (.w [45945017511968767, 3760880667369748, 56786890077030912,
  2007169101287715, 45832466638688248, 57015593159563145, 2310360021087645]) (.w [45791321062196076,
  30558795689466747, 56807509521511306, 2254560486504640, 56970444918769855, 45909695700926463])) (.s 0 (.s 1 (.s 3
  (.w [45787728620297882, 3609422295918456, 56877326202669993, 1978174027084299, 30639884762137100, 3810083801797278,
  29959357044514716, 45924813985808383]) (.w [1714557228741001, 2443940504140891, 3530465092208210, 31380130657873145,
  56799536518680633, 46006658882600959])) (.s 3 (.s 3 (.s 4 (.w [54224067111524744, 29501414361410083,
  3694634623942553, 30517220289640726, 18412591300968686, 45992502670393343]) (.w [3740540760340390,
  54483468689703525, 45833348362272767, 30551859196632314])) (.s 2 (.w [54514830301308363, 3187622259181624,
  45999924373880831]) (.w [54437783762685234, 1935557259976767, 3908422150855301, 45903785825927167,
  46001340289156155, 29664002113732629, 30487259564962532]))) (.w [2382643975952318, 56956630062517071,
  29763850658798263, 45967969817198591, 3913575702365417, 46159374046069327, 54336172942655349, 30749836474818302])))
  (.s 3 (.s 4 (.s 1 (.w [56871969200774523, 9839678363348738, 29667094758666785, 1835366603090529, 4013080005811360,
  45965633354989567]) (.w [56926943135096660, 29924928548632359, 30725508880133979, 9792282958671491,
  1860374868392533, 46099020224002903, 45996763277950975])) (.w [3677661716378978, 45906878202380287,
  30649920413836184])) (.w [45854460336269168, 46003016750333951, 56874100783972195, 30033160606778192,
  4073210009472424, 9792733426706077, 30824534617420096])))) (.s 5 (.s 1 (.s 5 (.w [45798438868090879,
  9770424781317099, 56971271526374131, 1715104851951705, 45736790963132583, 37508159023919763]) (.w
  [45885712603545599, 9795898006925446, 65250111681745549, 56887844504190273, 1806362100477405, 45668511383546448,
  30553779678554298, 37436817131360948])) (.s 3 (.w [45787580840848368, 9710644641342012, 37505175560146911,
  30646207499864201, 37378942206526623, 9823327525937896, 56975048118204287, 45852658535235583]) (.w
  [56898427007655685, 46047760680069542, 37392008475733928, 45882757666045951, 9664186787867169, 31060654610982022])))
  (.w [30642635997914027, 65693002666928533, 2731737610042387, 2108602290296852, 37328417550996988,
  45980820359348223])))) (.s 5 (.s 1 (.w [57497796591332685, 45462057029468159, 2445187698268428, 38439132745572206,
  45605051103993932, 67288944446233923, 3003665810813096]) (.w [30385075551578057, 45671769634465331,
  45510160663183359, 38067916064994659, 3219868124881597, 67464524554672392])) (.w [1813854120600845,
  45408318398660607, 45631030696665402, 57223881348461771, 2716714781318661, 31088559099185987])))) (.s 3 (.s 4 (.s 5
  (.s 3 (.s 5 (.w [45229304161763327, 18120814553288781, 3667214983427368, 30745918550763453, 29752723897849299]) (.s
  4 (.s 0 (.w [1250306751317389, 45428247046914047, 30511586868886850, 29443420729099166, 1661251857328713,
  4165912861544546]) (.w [1423088129535008, 9943403777310873, 64883077683069439, 4438041429944898, 30310308157180018,
  45376638719885311])) (.w [3591142955134120, 29906513589323292, 10160246345307684, 1471174497697400,
  30433452482627044, 45391344687906815]))) (.s 0 (.s 0 (.w [1959953426530672, 45543146012016639, 1755044287718748,
  29828587357602053, 3522149362309374, 29492961371797443, 3759437298431989]) (.w [29532899503484450,
  57133305501822453, 45558247933317206, 1822177099617686, 45449618804178943])) (.s 4 (.w [9887976788066303,
  56967076619521877, 45516541261404788, 29725724749158586, 65105074978927906, 1761020607384504, 29516746144957772])
  (.w [29698644077667498, 30743444801906658, 65099967228514020, 45407081448079359])))) (.s 0 (.s 3 (.w
  [65018679260529731, 4465667214112544, 29967258914783563, 1748406841118584, 45590356292534271, 30357865623739981])
  (.s 1 (.w [29580097615528626, 45800858261735848, 29983959221969298, 2397697034954449, 3990402816373365,
  1820469470924911, 45597022081777663, 65087517006737697]) (.w [4266998608081474, 45873566531376904,
  45600114458230783, 3682539950940989, 29567525638950153, 2001198363527847, 30212314009406116]))) (.s 3 (.w
  [65088450187834092, 1574016090246556, 45466248917549055, 40324933366554702, 9873924980671115, 30426312726618754])
  (.s 1 (.w [65209703546512080, 30040515296967914, 1872141324956072, 9823884251801007, 45650691993108479,
  65157960268151343]) (.w [65397647151083180, 45619630789623807, 9833646140607696, 30295053534277956]))))) (.s 5 (.w
  [45560758695149464, 55024031429683005, 2723767228097995, 3258199484779188, 31185998773772418, 45277888831815679])
  (.w [2584269399744153, 36438640000841685, 30666480039555322, 55800285071198116, 45454154289643519]))) (.s 4 (.s 5
  (.s 4 (.s 2 (.s 1 (.w [57017179194446432, 45595710661129366, 29506317916723718, 65249007870020401,
  56926403511387185, 9810392498831359, 3789192849477565]) (.w [56877054520703972, 65234507994364767, 9776857394184191,
  45650627012003463, 3735387016221388])) (.w [9650963312803839, 65256831142134301, 45695823775020413,
  29378563403962855, 56906050807983086, 3819162649112873])) (.s 1 (.w [57383102175563381, 57052017808898767,
  65147968501190660, 9878974536613887, 45654599663524039, 3547515389796236]) (.w [30434552030139887,
  45649111445143551, 9966201963255576, 57141620152134850, 3629491129824165]))) (.s 1 (.s 5 (.s 0 (.w
  [3876672585878776, 45677011552698367, 1940241516977132, 2543861457362782, 45910910736428939, 56851565907437438]) (.w
  [45758273578989705, 45575719043989503, 56852608923875879, 9863247886286258, 65205059754671483])) (.w
  [2553484996146903, 45847490729770078, 30470425724039963, 45904060703834111, 2823138427922473, 56692979494460949,
  65307651438785612])) (.s 5 (.s 0 (.w [2110720229331976, 30120709977628174, 29958604113459044, 56761946755929501,
  56806272587962417, 45795209052684287, 3878803476221762]) (.s 3 (.w [45829431352098815, 30372704119247238,
  37456600788370263, 30807834827854783, 56920690356759937, 9681924773387620, 45731883097536542]) (.w
  [45748911099488782, 9473418566342076, 30866727847106210, 56905157974628790, 37365700856887155, 45862691578839039,
  3945735851397441]))) (.s 0 (.w [3971917537584937, 56552080925235575, 30166134854219957, 2938927487763306,
  45912032163135487]) (.w [65443827479709280, 37103322293902002, 30281031972496815, 56729236065842409,
  30657614931346334, 9135989469131814, 72364500886410, 45879046814302207]))))) (.s 5 (.w [2765067466548371,
  31173628764577229, 45403164437905407, 67549115505950767, 9379660345403813, 67197890237635907, 3325681527166738]) (.s
  4 (.s 1 (.w [3099610985745906, 45391413407383551, 64833826332270097, 67535166351912254, 3355575853032351,
  9036570931948854, 65141994608609779, 2854059298174762]) (.w [2841348462351593, 46007420390361084, 31062784912060868,
  3799156619671615, 9051194401757435, 30270585996048496, 45671513994559487])) (.w [45427147469746537,
  2880659855625140, 9158863139897343, 67434835139780232, 28467044965673537, 2652574032708282])))))) (.s 2 (.s 3 (.s 4
  (.s 5 (.s 0 (.s 0 (.w [30815737652407249, 1439543860851714, 45761402819183688, 54729290784178175, 1718825095208697,
  29928651281855768]) (.w [54734908668364115, 29629102370062871, 1491098217158671, 37755924102512302,
  67403156011011300, 9886054339816268, 45807441119543295, 29998607340929504])) (.s 0 (.w [67376767968109122,
  1476108851015915, 45833485801226239, 9922431199401580, 29819594099516635, 37872970248041236, 30065603384201875]) (.w
  [31100580771328831, 54854981027921670, 9928796157247487, 38023386061384106, 1454113482556614, 30119068170481656])))
  (.s 0 (.w [29511791377144730, 54467263419383807, 45905724087012048, 30386384160967440]) (.w [45892653270695935,
  37684280862521627, 30445558608961317]))) (.s 5 (.s 2 (.w [2818610435338504, 38152426526499004, 54989119125716991,
  29714791512412946, 47406823398736101, 31025887793518572]) (.s 0 (.w [29250720150585343, 29536019673137059,
  54871400900808230, 2740018062774914, 38215060978909253, 31205446567687011, 30990023660804345]) (.w
  [29325718856492642, 38192777782815528, 9755623075872767, 67279116999804455, 30865358855771451]))) (.w
  [30722072866979839]))) (.s 4 (.s 5 (.s 0 (.s 2 (.s 5 (.s 3 (.s 0 (.w [54649782349594623, 29311476461543825,
  66954142911552898, 37904635394241068, 3501601963777727, 67327151844743590, 29580858739354352]) (.w
  [67329076255972065, 66960877905643821, 37839701662495129, 3597121726846056, 54669510275215926, 54591851830706175,
  29628147332985093])) (.w [3590389896721722, 54631778730818144, 29502318374601220, 66768602806729639,
  54357587134513151, 37848874384373691])) (.s 0 (.s 3 (.s 4 (.w [3894539761582024, 29525616035737261,
  46116945749999340, 54351550155006945, 54451389220257791]) (.w [29719455882593146, 54535295701352447])) (.w
  [3770776586999748, 37673603000443238, 67130476462351902, 54369956640325631, 29250520691502394, 54422058712966753]))
  (.s 5 (.s 3 (.s 3 (.w [31387690110776882, 67401300435107881, 29515652728322149, 54486023836532735,
  67148137437464587, 9798641529669663]) (.w [3716486928333741, 67242283379937929, 54490628041474047,
  67543618622549852, 9842210002546130, 29436216304406664])) (.w [54407271316193279, 54633504412596017,
  9737497206901618, 3770776372833738, 67249224932586095, 29400750020600184, 37759311363690595])) (.s 3 (.s 3 (.w
  [9775449440039110, 67427413273274405, 31315603315876556, 37714624247273107, 29516943897160453, 54492895784206335])
  (.s 4 (.s 1 (.w [67210260020243316, 29402109341089326, 3871655445554140, 9840808789525121, 46044671495973766,
  3737171519100386, 54416411006599167]) (.w [37695931524579327])) (.w [37681576616446684, 54484855605428223]))) (.w
  [54414349422297087, 54358956127395265, 9750279168253756, 67355053146075272, 37591827641618573,
  29354020325925570]))))) (.s 0 (.s 3 (.s 4 (.w [54407133877239807, 46017648692010609, 37630583286904986,
  3697451991167030, 46154641127058684, 3881551398329156, 29451474880039326]) (.w [54514886016761855,
  31186274049948621, 38257301316674615, 3597397039242644, 29609108001513655])) (.s 1 (.w [29446644714917230,
  54367826336546815, 46170214334910751, 3749061918792091]) (.w [54414349422297087, 3393025222985527,
  37801014166791460, 31170812096197242, 29381998786229467]))) (.s 1 (.s 5 (.w [67475038992343966, 3445258576057132,
  29594248814788607]) (.s 5 (.w [31440538077402114, 9792891141483653, 3791462526346394, 54510487970250751,
  29471640773455108]) (.s 3 (.s 4 (.s 4 (.w [54409737694175552, 3894676943244780, 9790670009008127, 46108570966931910,
  67385288123927427, 46000082823023360, 29514328453678482]) (.w [37628394202860425, 67370101122503042,
  3703706277858941, 45977995641614248, 54427882327529796, 9826885173247999, 29682146558587711])) (.w
  [54448090685374463, 3729341654182972, 67454076878207099, 30477246278927938])) (.s 1 (.w [31288596579377976,
  46047142504224963, 54332501822643376, 67473524470353477, 9692676035182591, 3911377110664144]) (.w
  [30665380587221092, 29306531657735444, 9421314947814008, 4024144564533590, 37626318694645759]))))) (.w
  [31121679128233717, 54463621287116799, 37655405252034616, 29482415235586165])))) (.s 2 (.s 1 (.w [45993959506955026,
  9860096154851921, 67337119317159291, 29762299889922195, 46048440324456447, 67181810322625888, 37805010728666992])
  (.w [29575768025898845, 37806569882124287])) (.s 2 (.w [31493244478940453, 9792387995926527, 29594425150118549,
  67404325097380448, 37626114033175651, 3489507002419897, 37696181596157229]) (.w [37395429926234733,
  66655143961069875, 31255477169363167, 9894986174693375, 37665475743936653, 3845682733169811, 9606305321445545,
  29578280824898987])))) (.s 2 (.s 0 (.s 0 (.w [46107277936743868, 31327972778462310, 30472965236921560,
  1697173243672454, 54319104227540991]) (.w [9734198287842134, 54314912339460095, 30946649412472491,
  37615461199906914, 30579549223045063])) (.w [37653918823760023, 54226937844803055, 67311277341004383,
  46056617942188031, 30647451251311946])) (.s 0 (.s 1 (.s 0 (.s 3 (.s 1 (.w [3988204750484734, 45936777958182311,
  54400721887680975, 45991746756149247, 29565946074670263, 30774507469007804]) (.w [4045859897899159,
  54319447824924671, 30295677677203008])) (.w [29481623343155605, 46049375711179874, 3983051210956941,
  54423909607684040, 54301374602543103, 30546840832097125])) (.s 1 (.s 3 (.w [3987036943008336, 46036956008673795,
  45983019382603775, 9662214523151461, 54363735209044683, 29508908335527425, 30829622002518707]) (.s 0 (.w
  [54323574610287109, 46064589401489407, 29481766177815888, 31217472176791877, 3983050698956362, 30943900242709141,
  30622635965932374]) (.w [46094551093346303, 9729777896932684, 37487237948555789, 3990884898977598,
  31171842229951283, 30648134550153749]))) (.w [4110868768253989, 54340957021143039, 29257739726711255,
  37493189396450596, 30409201398859458]))) (.w [29104902819023873, 37484377378308915, 54182077590929407,
  48181424349231012, 4125918052270308, 30275473553585579])) (.w [37431540584921943, 31129717424330163,
  9663264099139583, 46117385308907836, 56873067045113990, 30461287315494431])))) (.s 5 (.s 4 (.w [38110172530343935,
  30361021393219314, 37936940648536354, 30841586964395466, 3267830396122751, 29134815982070972]) (.s 1 (.w
  [54924723980965327, 29003666133023777, 31217757098807178, 29514121904914431, 2840012283111539, 38302552451529892,
  67494554653689148]) (.w [54703040635130684, 37997549323819852, 29007315763986431, 30817249901487678,
  3107569551216424, 38260902820604849, 31166141719348360]))) (.w [2919208620960315, 30557078665408891,
  37784930180402031, 9266861112579210, 28765736599995673, 54397581869973503, 30904048305950322])))) (.s 3 (.s 4 (.s 5
  (.w [30777598948989938, 45428521924820991, 4123718507234629, 29664224021999134]) (.w [4399833506617865,
  45565960878292991, 9668300812612600, 29142572022604337, 30185039220061873])) (.s 5 (.s 5 (.s 0 (.w
  [55064641830649855, 3486483278454175, 45255927800117498, 31100581683873199, 29326822151957132, 29634247506865397])
  (.w [29238700279491650, 64346731096385849, 45271978956816383, 9728655138370382, 31231421859843258,
  29782066768820027])) (.s 4 (.s 0 (.w [28933876378961159, 45482525681814697, 29324065936724216, 30829279762608046,
  54996334670774271, 54809336098616210, 30324945073425207]) (.w [29073159315141848, 45356435193724927,
  38087022670831284, 30521689597004427])) (.s 0 (.w [54980185593741311, 28925707196751105, 45372396377115591,
  54893539840163655, 2981326171940605, 31100719455433102, 29228604378905745, 30799589203625910]) (.w
  [29302135086933216, 38026543746031594, 9386226864938558, 64208050042536669, 30913732874494011,
  45276377003327487])))) (.s 5 (.s 1 (.w [2496443269001197, 3631480777339955, 28804211249925010, 45567953743118335,
  30966028007698513, 30658303439943675]) (.w [28750098762563583, 9331049952195392, 37687619836524792,
  45611217503569972, 30546985231016063])) (.w [45677441013901156, 9210677625356287, 30897307908350059,
  30464240152437569])))) (.s 4 (.s 5 (.s 2 (.s 0 (.w [31120374556504778, 9500425494889262, 3640970624827575,
  9032178090364122, 45539375960267198, 29382592826441727]) (.w [9451676830269439, 29790517282279518, 3749405260044987,
  30410224897694996, 37782046722279465, 186986753000983])) (.s 1 (.w [45547887655911423, 9097462087269460,
  3954189976543023, 9382931338765084, 29291427869033453]) (.w [9081828606476287, 3956867686784705,
  29248951550317751]))) (.s 1 (.s 2 (.w [45937819869369133, 9381720402952191, 4135128083538273, 9595359034200286,
  3535480511894695, 30235209512049472]) (.w [4216284611162303, 45571806010055820, 23373961132717, 30062439890802064,
  9258368942211071, 45863638480508139])) (.s 0 (.w [2130303778815, 28913128532872425, 37555061531512108,
  3969719573907908, 30573709425646806, 29870031182953735]) (.w [9148211621003263, 4295517329665907, 9404419837999249,
  37548740628937778, 30896551794282336, 28971588200820820, 30039143281324904])))) (.s 5 (.s 2 (.s 1 (.w
  [9593940121822458, 29097069630118065, 9486380166021119, 45498620978665664, 30648132271959088, 29359093878110061,
  3386224656847573]) (.w [9244625046863871, 30954140006587067, 3472191380459581, 29363083891464598, 31198780185422360,
  37829534731839943, 29207796869292729])) (.s 1 (.w [45410998458253311, 29286123897779044, 9054190529671346,
  29121804155951184, 9328370097959169, 3665154616260024, 3516583124266201]) (.w [45592832099339827, 19999018436269509,
  4133614113807755, 9114264199495679, 29361369427737113, 28956611789591314]))) (.s 2 (.s 4 (.w [30398611593584575,
  9187656600649727, 45584405903971807, 3620625267834521, 28857396595972454, 28997216186585314, 30630612470858428]) (.w
  [28843709013863774, 2863889599052567, 30644834362633113, 45479733074814531, 9204905189310463])) (.s 5 (.s 1 (.w
  [3799776027841136, 9288875833202780, 45596884642824191, 30580512509038531, 28900669241766329, 9175619396063494]) (.w
  [3929654973954385, 29496949573453130, 45647410021040944, 28675266353939984, 9131100471295999])) (.w
  [30341093977655023, 45729052007927963, 9055990083223551]))))))))
set_option maxRecDepth 100000 in
theorem root23 : check ⟨true, true, true, false, true⟩ start tree23 = true := by decide +kernel

def tree28 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [1502139041972223]) (.w [1705754851540991])) (.s 5 (.s 0 (.w
  [38328226719461335, 45241948545482751, 55074126502394987, 28873250066208276, 2556229733707176, 1681885801752109])
  (.w [45213704840544255, 38292774461793207, 2581928320435576, 66596939380893159, 1647187336712878])) (.w
  [1880645919834111]))) (.s 4 (.s 5 (.w [65496534640868704, 933155092258795, 66442939903202082, 1517738363191295]) (.w
  [1572645225103359, 65728966221105041, 28524031023154608, 1355285929916054, 37379439750502678, 1791859687588774]))
  (.s 5 (.s 0 (.w [45231820632460856, 66672603482327890, 28645851316355071, 66860342597713865, 2211520915109885,
  38334435894414218, 28756326968038590]) (.w [28683583486030184, 38308056226661579, 1918909666708041,
  1684944713800240, 45294967640463813, 28495080784396287, 66740363586201833])) (.w [28426086429753343,
  65681873618108350, 28109642219292237, 66923425965007428, 2013808198596946])))) (.s 3 (.s 4 (.s 5 (.w
  [45300841137045503, 29421835014324314, 65220695566294861, 28904247291762348, 66187302165029071, 1431044839030876])
  (.w [2174080206978741, 65400957108941591, 1672219746893823])) (.s 5 (.w [28595641978805648, 1288780297427276,
  66357932975329955, 29219453289399119, 1695383632791801, 45154262493167615]) (.w [45208350382924721,
  28089502161045978, 64648437080043642, 28878123508835031, 64977109276925831, 65326324173682459, 37988470385137666,
  21343994717048966, 1884013174194175]))) (.s 4 (.s 5 (.w [65551388983251231, 4201234671323702, 1511733198324287,
  66163120636658191, 28899494904987647]) (.w [66419505507877351, 46024677113095807, 1734282168889953,
  65536892996369383, 28660557284376575])) (.s 5 (.w [1643498981439000, 45213704840544255, 66685450184873890,
  28712411496961211]) (.w [22072283644081655, 65128410284651110, 45458118076214862, 2175317456514881,
  65722219374448045, 28097609031326092, 28497279807651839]))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [29128827182021464,
  9963100160318088, 1420362864656383]) (.s 5 (.w [21165393273888114, 45953508113555011, 21385777922701845,
  1589962533240831]) (.s 0 (.w [46066281712911831, 30193208334362140, 1696134124797951]) (.w [65479632888303087,
  21349985629729073, 21604923023784711, 30065054613054924, 46136386580932067, 1667821700382719])))) (.s 5 (.w
  [67336016817674795, 38526132896307220, 67281384789586744, 1473964056510463, 28723393252693186, 38475094681851144,
  28669152371916247]) (.s 5 (.s 2 (.w [38180144508303499, 9055206795398923, 31249633152149413, 1798526145134591]) (.w
  [31300966459130011, 38724596016803685, 21560465241226262, 31351406742153903, 28611285419556863, 28563484220177772,
  1808028730920718, 1772689093343085])) (.w [21714739154115657, 31297668128088454, 28378374831835675,
  39108120327809052, 38799441340386898, 9183464712568831, 1885658145167300])))) (.s 4 (.s 5 (.w [67094536195896330,
  37540060380509103, 54376625799560567, 38118853622336152, 1603779526677517, 28979346936954879]) (.s 5 (.s 4 (.s 3 (.s
  2 (.w [37481838820347890, 46029381312817912, 1634149156782079]) (.w [37624544670412177, 28858696729269096,
  21263869586623724, 37417357065770337, 46047684410212351, 1551574836657760])) (.w [54329501327618394,
  28705415229639584, 37492109556580351])) (.s 3 (.s 3 (.w [9443959628872558, 29005960421501884, 37521537658532128,
  46058679526490111, 9261459263461432, 1695235695171211]) (.w [37488635728280865, 1792776748782280, 9355675721269247,
  28813761335378886, 46112466936267460, 9211572926007588, 1694077495502329])) (.w [9358004256056457,
  54191123501106591, 1968134300455568, 37842582923724564, 37354327005724671, 46140015544953911, 67000184581018378,
  28668184031216381]))) (.s 3 (.s 4 (.s 0 (.w [46150076430548991, 28536114889211532, 1736650709292144]) (.w
  [9429551499804018, 46130491379679231, 21486520550090900, 37376611663064268, 66087177338678968, 1697044489413588]))
  (.s 2 (.w [21302900654487180, 46274596122394623, 37285967738072815, 9220906166198215, 1871140259167133]) (.s 4 (.w
  [65823640625913193, 21470920971903877, 9178453545200749, 9303537313856290, 37314682990791149, 46197699027927039,
  28734719316802090, 1767008557022639]) (.w [21570976493011221, 21448929460210929, 28644770674423313,
  46228554072981503, 9239875669192128, 66035502932495002, 1841922574873130])))) (.s 1 (.s 4 (.w [54242386748319699,
  46092770316507779, 65670808930368596, 28599793683261687, 37345393473748991]) (.w [37262359932172738,
  28687822197997688, 1984624252612372, 63102415427076095, 65831132027546270, 21648079985832174])) (.s 4 (.w
  [37165215237944728, 65722141916952645, 28714444108593740, 54120230061867007]) (.s 0 (.w [2127080798676554,
  213650669492726, 46374747335779045, 28612142172640085, 54066972467396607]) (.w [28619542195109842,
  46192330140955103, 9142568863305493, 1929109545581205, 21599012580357140, 9041627712585727, 37296859881605884,
  63051706529308844]))))))) (.s 5 (.w [38291623742878567, 1896138866067252, 66981083121754369, 28762468268376063]) (.s
  5 (.w [67528637055633725, 1790239106068534, 38048809410825296, 31022927297851048, 9241257792503807,
  28563491321619650]) (.s 0 (.w [9067328796884991, 63199666230639006, 30865353027414473, 2001549885147116,
  28443909666316021]) (.w [9083546593394687, 1925326814256480, 28133206578701286, 37285200190977843,
  67241114686322802, 21756930482756319, 63253535307513016, 28458867854606568])))))) (.s 3 (.s 4 (.s 5 (.w
  [1328137494355328, 20752050199052928, 29107577480544255]) (.s 4 (.s 0 (.w [39436115964580399, 29695421003925237,
  45975407483154672, 65512271863510619, 1519181472202751]) (.w [1314328712052735, 45764501154766328,
  21155374209867069, 29746899952852361, 65264616374809943, 65544659385942750, 29163210657128256, 1480166358543059]))
  (.s 1 (.w [39568127962806965, 29189891056157807, 29353870207592284, 65175978287826264, 1771107073916927,
  36718714156754554, 21367435486155303]) (.w [21243949118210247, 46121011099017534, 39628051286970265,
  28952889938411519])))) (.s 5 (.s 5 (.w [31443696452927739, 36028865738440703, 45231742575763870, 1334634407407662,
  55180092631103754, 38714364715164593, 28977050846705193]) (.s 4 (.w [31503483115626343, 1124462796986714,
  45069016243863394, 1570132568994396, 28871663516909567]) (.w [45214185876881407, 28600916745096906,
  1387047349941589, 38627976821552947, 31330928213602937, 28776726751785000]))) (.s 5 (.s 1 (.w [31250938011564884,
  64712827053017246, 21302702126742831, 28439967764054015, 30875249387206721, 28642335410490073]) (.s 0 (.w
  [38878664207496865, 1687832558108945, 39541462834836735, 30983414919448666, 28691893365768191]) (.w
  [9185991957652581, 9276041883034308, 31203659552907597, 21231985351526847, 64641329584869847, 31039420926487358,
  21437661967095066, 28717250852683775]))) (.s 4 (.s 0 (.w [39395849036608930, 28123183207937383, 1720744470501313,
  28619806634672127]) (.w [39453983811478342, 9129657362284543, 36463263449822361, 1826183587482439, 9037120829008868,
  64768109260041754, 21535379228966962])) (.s 0 (.w [30516878620099179, 38987103561652184, 39330355850212360,
  2099315796320676, 28453024464633855]) (.w [28331550887585249, 1918443389485995, 30741795547755153,
  21531944051932723, 28414276144014735, 64801714682503423, 48447231098879])))))) (.s 4 (.s 5 (.w [37488488364529123,
  28962579384631295]) (.s 3 (.s 4 (.w [65516821713892438, 29274577174302846, 20960611618303371, 1400647888929403,
  46101285602066431, 28867855216061902]) (.w [21589393001057728, 29153298311370918, 65624376001214004,
  39387876210320054, 28780129173897215])) (.s 0 (.w [46209004811071277, 28688663550361599]) (.w [65963692719538003,
  46189086510565624, 46095794885962394, 65822676457294421, 37435400269345058, 9058189106479103, 28713247886963544]))))
  (.s 5 (.w [28784252342501375]) (.w [21448312890170671, 68719476735, 28580150977968009]))))))
theorem root28 : check ⟨false, false, true, true, true⟩ start tree28 = true := by decide +kernel

def tree29 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.w [66178989217523624, 54862951741761660, 45939248946942874,
  1205135945266505, 29304472032902859, 1549555480920063]) (.w [45912202438669857, 66448852314593295,
  10233035414990280, 1520693300690943])) (.s 1 (.w [65581476644281727, 1755232874790911]) (.w [31381986554552017,
  66972971532373191, 46004391139868671, 45766076927404409, 39756417134238282, 1752307952989952]))) (.s 5 (.w
  [2651818108192154, 66430365952980954, 45465255125127195, 55014751490539519, 45209131576344328, 1735015010406091,
  67057500209105781]) (.w [66588967426078835, 31480049344800422, 39237930402886672, 45766278152978431,
  1950637425464293]))) (.s 4 (.s 5 (.s 5 (.w [3823208833680876, 29411609774721967, 66653842000188996,
  18217861777390283, 1407924639367167, 54557415020023791, 66455861330318828]) (.w [1558145415512063,
  66754516223408302, 54495047795581970, 54578721373595676, 45920518183691521, 66578659704939612])) (.w
  [1856750335270565, 56889144424991904, 66880819720521853, 28128393689381954, 46080807197999103])) (.s 5 (.w
  [45493530549813247, 2133821411654474, 66843165778031465]) (.w [45880146325929983, 28200693779540030,
  28474056032615548, 46281753144099075, 66482589645418360, 67174526486570626, 2109842242435050])))) (.s 3 (.s 4 (.s 5
  (.s 5 (.s 0 (.w [66936068941398990, 55030832709588901, 55401259528331239, 66494409353487850, 1299118826010886,
  45467210990223359, 29219269155001305]) (.w [67086358911762963, 29427201876595482, 9957340700373175,
  45266687557107711, 1338682553774250, 45663067078997326, 66226748157042158])) (.s 0 (.w [27079666206912574,
  29097771263128118, 67109380046503914, 40138841088426485, 45540946988761087, 29317525689933505, 45392122549061590,
  1530294974858115]) (.w [66623052154940414, 29193203965198946, 1409723108828704, 45052836582683833,
  39924298317409915, 9689393662428410, 9832933827233934, 45443640209702911]))) (.s 5 (.s 1 (.w [40007036774874841,
  45581369332856368, 9554006733312550, 1997552533939641, 40290366809419857, 45383167070175231, 65356076021390116,
  1675934022212471]) (.w [1802583202808442, 40088881504544312, 65347962009331550, 45557439663177727,
  39730097484328689, 9545084119911386, 1972735967857992])) (.s 1 (.w [56141242268918642, 1796258402402303,
  65448540457453849]) (.w [9444069796783348, 2065169977711293, 39727901354081462, 45617431766368255,
  55950854062034924, 65530353132351101, 45871641281959658])))) (.s 5 (.s 5 (.w [54877590525946250, 67035987871473414,
  1679787095164102, 28990017449862195, 55413076760645545, 66472556818941791, 45175290653048831]) (.s 0 (.w
  [45447694658830335, 67110823145890132, 55123700640485201, 28898563240240318, 40088675856963137, 1652247512655295,
  45301112976219604]) (.w [66831684970246451, 9516699857334852, 45271016884142079]))) (.s 3 (.w [39559263839493832,
  1959405275199783, 45167044315840511, 65307762240347587, 2049015142163392, 45389255877430431]) (.s 5 (.w
  [2223900058050940, 28812291872271596, 1953437906891710, 9404365618495514, 39934881543297839, 45729884728334792,
  45472158792548351]) (.s 3 (.w [65251552947248563, 9289660297619629, 39483809160244961, 9200442253260397,
  39619390407623462, 65129027718734940, 45476007083245567, 2191755481671678]) (.w [9188962270707711,
  65402530113300437, 65003884879737104, 9301674835668699, 45587673879126471, 39463536946450474,
  2135005579421392])))))) (.s 4 (.s 5 (.w [65694038483898455, 4399833403020464, 28770120332252006, 29029055460956748,
  9508370401948719, 45831973972738047, 66315329506479309]) (.s 0 (.s 3 (.w [2392061014381516, 65638510515642858,
  28990701361667637, 28727912786525914, 9421248978572460, 2076568311732912, 45916979965460479]) (.w
  [28659928587196560, 65730875726409285, 56259399412289443, 9150571038689645, 40454056713251730, 46008995344809983]))
  (.w [28860853062788646, 40497899544390267, 9270472013027140, 45952507934932991, 9341971239173721, 65957023212226611,
  65862548225292167]))) (.s 5 (.w [28436535868850858, 45370110369595391, 67214520407605677, 28992351204317371,
  54842484241101225, 28706139458923342, 66693559557737001]) (.s 5 (.s 0 (.w [46021178389331443, 66060652952262141,
  39540087818511234, 9500833971091035, 45650829432061951, 28565921705337464]) (.w [28457718292029143,
  45602979185705912, 9254726809944063, 28673085806468908, 45734237432419988, 65829486905303396, 66845565815773606]))
  (.s 0 (.w [66006295092194277, 46058803848772494, 46202733592453977, 56136528439698181, 2215066245757148,
  9270738424189713, 9141202234376191, 28460356095751079]) (.w [28415037025779576, 2012591855084805, 65652872581127589,
  45815314137485312, 66021071386935031, 2303479967813557, 9169171061407743]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.s 4 (.s 5
  (.w [45809886448326614, 29447753721058617, 9935567429495371, 66500320369922079, 18059853517879531,
  1314534870482943]) (.w [20881375659257887, 29710660154644929, 45877451932802631, 9819754937528890, 9955560499043899,
  29346109368425915, 1432388773085183])) (.w [66524371764952092, 39765075301038109, 9659102085398645,
  29314497349798119, 66867350560235181, 29098518601124523, 1487914110287871])) (.s 5 (.s 4 (.s 1 (.w
  [45947144128608787, 21195010787815056, 30397098581586706, 1596903200391167]) (.w [9578277192724826,
  45955119275048959, 37609482602406650, 30067865256017261, 21322004915127992, 1547081525655596])) (.w
  [66798561526172224, 9722178230147748, 21100935914950372, 9517766560783096, 46022644583303663, 39599256334485600,
  1674968525963263])) (.s 2 (.w [39167628600688677, 46126018802647732, 30560653019663412, 1787599748333567]) (.w
  [65838138261968164, 39690652299460827, 39223222662178451, 46058748245966847, 21301048560953333,
  1718434594198611])))) (.s 5 (.s 4 (.w [47381393393919367, 38786037516484631, 28907719638645183, 1508392514355199,
  55063651544612652, 1764456586541430, 29193771287865229, 67167658614046043]) (.w [28711272258207743,
  38362856911804143, 38710750902549652, 2106532100628898, 55116415313917748, 67402678758285858])) (.s 4 (.s 0 (.w
  [67247438283558903, 28704694665379499, 39136439732134366, 1857762334081023]) (.w [1978027621019944,
  9334097805574143, 28646747262529529, 67016883533323049, 1804530787621265, 39238138610851082, 67396970683595537]))
  (.s 0 (.w [28517552053288959, 31247640546031194, 45699867748713288, 9149388061051950, 31351269435115640,
  2119404651475953, 38928426360233732]) (.w [2004217830583663, 39068608549758072, 45719302456894979, 9287195903372488,
  28772522178456121, 67434010626233955, 9066023126827007, 31173080516651984]))))) (.s 4 (.s 5 (.s 0 (.s 5 (.w
  [66671297408221655, 54493582978973695, 3713395396549763, 29451952679956091, 29145060367396348]) (.s 1 (.w
  [66972767293755048, 29389125301143908, 54417805776611254, 1541818154755811, 29115353472942976, 45993215856886621,
  54522445159202815]) (.w [29502168719180493, 54333741476085759, 67211978148487161, 1576294024110993,
  28986104286418137]))) (.s 2 (.s 5 (.w [29417708479053823, 66609802924117190]) (.w [1540202128577915,
  9692209890714714, 37685579260706479, 10022126848903683, 29476602675994111, 54452007695548415, 66819317576279345]))
  (.s 4 (.s 2 (.w [29407889070179876, 37781943341697426, 1473526446150098, 29076188619403977, 45852061172124802,
  1283062940416685, 46004459859345407, 66587528646797166]) (.w [1354136163764816, 45931892091912191,
  37773675460516089, 29110197135670552, 29036811231618919, 66489945191932958])) (.w [1670501759975423,
  21093174425572083, 29011227888196653, 66649383879490211])))) (.s 3 (.s 4 (.s 2 (.s 0 (.w [54155566911194020,
  37519409006444268, 1663801362269671, 46151107222700031]) (.w [37553435843137423, 29912145183468390,
  1705137975183707, 1730045786437568, 9605224784506816, 46182374584614911])) (.s 5 (.w [9506318476565969,
  28914900071571389, 37589635685352629, 1544426796011175, 66567801309439413, 46045416667480063]) (.w
  [46128635953807359]))) (.s 5 (.s 0 (.w [67011661031030484, 28829212678909159, 46095719324450815, 1777818708098185])
  (.w [46146325693977696, 28846308567156937, 46029270488266858, 21219818640585990, 9478683584626687,
  37619176462206488, 1649624247285955, 66524507987176983])) (.s 2 (.w [1891473999359933, 9275950083382400,
  37428004451588622, 46263188689256447]) (.w [28644349225036388, 54162907295477531, 21548436383797901,
  1937689930223251, 9322048859356444, 1750913718255725, 46189590129672191])))) (.s 5 (.s 2 (.w [1777019423986890,
  9457618420865627, 54209977698484223, 67129033790651208, 28822256184840653, 46038761425051920, 46302084243913671])
  (.s 0 (.w [54227999583170484, 37771328918877071, 28661415820066066, 67120787504033960, 1937203894477748,
  46222850356412415]) (.w [28641697349471779, 54133577907792251, 37549945746955239, 9365706880370666,
  46070050509470844, 46183267937812479, 66791141622417932]))) (.w [2017467109219638, 9270875886977023,
  54093826792070663, 67345774596074755, 28566415585294116, 46283031298686862])))) (.s 5 (.w [54923119030397335,
  28920591784345599, 38503810688136880, 2037691277545423, 67224143899102463, 66982867932706118]) (.s 5 (.s 0 (.w
  [46017265609318806, 1991246423366777, 31021553655530797, 28708729637568511, 9345303790395292, 45806303316957370,
  67340758658319842]) (.w [28763028389344924, 9138178577399807, 9419209872136295, 45799967637913029, 1935364292753145,
  21420754524309637, 67281453802479303])) (.s 0 (.w [46245001226037973, 9142370465480703, 28550345827239411,
  67436965227396201, 46031889645893181, 28400803667104065, 31153081523720948, 2147573677420949]) (.w
  [9163215679460873, 46145014803903854, 21759129238932966, 2060633349700942, 9233148894248959, 39088463147820688,
  67433666851346519])))))) (.s 3 (.s 4 (.s 5 (.s 4 (.s 3 (.w [9940390319743097, 10016832470529805, 1312198408273919,
  45542228364893483, 66409952959431714, 40121730042569145, 29471594237535883]) (.w [9922016547111890,
  66280348602597101, 29406249191947100, 40100013775122680, 45710752815775743, 1487131401090662, 9832258884821852]))
  (.s 5 (.w [1200523158697525, 66902057100076075, 29230035588087807]) (.w [1524108956341865, 40019269910538927,
  9671372997394431, 66660849425947733, 29054049585920751, 66775196689556117, 29109791976231357]))) (.s 4 (.s 1 (.w
  [9657800984588139, 45877603705290751, 38045783727109728, 39919489911391272]) (.w [29456211201481701,
  29584149034168777, 21019094884121054, 1435834154896653, 39748652493958116, 45914712222728191, 39833863277089834]))
  (.s 1 (.w [28839855156439652, 21253834978912362, 9464523332038623, 67076806587815600, 45865783955292159,
  1523450743413861, 39751884754448090]) (.w [21272806532165936, 9463083212306563, 29109146578581759,
  21021912612351148, 45931273616621567, 39670526901708238])))) (.s 5 (.s 4 (.s 2 (.w [45401661459320015,
  45260870857131308, 39287069175391202, 39583450705889456, 67155011878823845, 55270954309778991, 67428856702057889,
  29000168938405887]) (.w [36104678436460579, 66889202210393811, 39900590706487868, 45204702589091839,
  67497507632726244, 29054220841462017])) (.s 0 (.w [38925739579009957, 28817901826460305, 45228891844902911,
  67545679616906999, 31224550325027199, 55176556913276783]) (.w [38522086362458283, 9398705401220693,
  36044282922925773, 31430984214286360, 67198646256339625, 28935269133927494, 45147734142877695]))) (.s 5 (.s 4 (.w
  [28694452488698753, 67433736343931153, 28769371720601275, 1891575576402499, 45670596735775852, 9365571325919231,
  39561602564897129]) (.w [39411033798959075, 31191565969463206, 28630552308890592, 45536686381203455,
  39502087532187234, 9261916296350235, 28587957990296121, 45481174699986355])) (.s 1 (.w [45571114839048191,
  39824105195114675, 9203375227331575, 2253863023677723, 2512042562107067, 28625720876715996, 39415229226713500]) (.w
  [21769299852209244, 28386850893144678, 9132818458214399, 39334758492263327]))))) (.s 4 (.s 5 (.s 1 (.w
  [45729463265419782, 4253529561018906, 46025831616610303, 66588969675390192, 9471702167937070, 29037595309469147])
  (.w [45892996868079615, 37616295571336776, 66708815690955583, 29025298624537735])) (.s 5 (.s 1 (.w
  [54095769494518475, 9305212607599964, 66839518417659885, 45920484658774015, 4266517516167857, 46233098681911093,
  28878350480180964]) (.s 3 (.w [9349099721323865, 45955119275048959, 28924268050645463]) (.w [66719946521436319,
  4498102141831326, 46101216882589695, 37507796828159609, 9298960408519274, 28805657223750517]))) (.w
  [29323632182684216, 45978833680751273, 9200502062599508, 39427388064178309, 28979773856414848, 46112074559913983])))
  (.s 5 (.w [38382649479352042, 45226622318067572, 45686736760875022, 55050772222545231, 67248605817563480,
  66736852766724347, 28842732617203711]) (.s 5 (.w [28798021003330662, 45959137628357660, 28523958138584909,
  45788745115436845, 66925967394663554, 9238577732911103]) (.w [28478601071011023, 2384980304337024,
  45975649051904512, 45693439405578668, 28701792862375307, 39450960037962233, 9139415527981055])))))))
theorem root29 : check ⟨true, false, true, true, true⟩ start tree29 = true := by decide +kernel

def tree30 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [9992959397141173, 9758199082621536, 66395659171124335,
  29488020582628021, 36276052975553425, 1611540448935935]) (.w [1820585097166847])) (.s 5 (.s 4 (.w
  [36117720021860351, 29108890861893175, 2172706819987975, 58228143205123137, 1796496010713440]) (.w
  [1980866677886287, 64392005357360659, 45052282789691391, 2061318797999878, 64288820438918033, 58155301272675953]))
  (.w [1999805492494335]))) (.s 4 (.s 5 (.s 4 (.s 5 (.w [66155836594395062, 18174486822736773, 10012709145735549,
  1392737635008511, 57190970744271884, 29220930070693659]) (.w [37527793621227491, 57083701456659201,
  9873993553533921, 66606010479277312, 29226815237691843, 1652978293407743])) (.s 0 (.w [29155238101686934,
  66414356019208078, 56837197937101827, 3456178000809762, 1777910302113791]) (.w [9726623456690175, 66467477321841252,
  56977795491919383, 29103737960064633, 37215763256800337, 29128287639664928, 1793828844634872]))) (.w
  [37356931462709738, 65588275000491948, 56733849640961898, 1943524241047551])) (.s 5 (.s 3 (.s 1 (.w
  [66834780216766422, 2559899823756017, 57634477658061125, 45055211505380406, 28960983556144835, 2141711211954175])
  (.w [37669958971564670, 2206224779474898, 66873122704862820, 57873966728840525, 28895715333767167,
  2019123338708713])) (.w [28777449114304511, 57651657255125025, 9386013612588577, 2616364604482139,
  67206411706507573, 66964727633912093])) (.w [67355739638262191, 37509319062368662, 37140961669918290,
  9277472956743679, 28547806741130540, 2149246855949919])))) (.s 3 (.s 4 (.s 5 (.s 3 (.w [64926378081582373,
  29250928086797271, 36204444001501183, 29728737133530394, 1494441972730141]) (.s 2 (.w [36103225320557389,
  29485888106256427, 65047393150718628, 9794380860751871, 1644637541867965, 29195828741461288]) (.w
  [36053123713728511, 65088440852290942, 29480872951895574, 9937335704910119, 1794164859358569, 29120461404913154])))
  (.w [64700439047477847, 65325223544751594, 9186284558930635, 65006039297660877, 36531207459520066,
  1810689492516863])) (.s 5 (.w [64480467365602718, 2064703356528133, 29100241354140722, 36142616915628527,
  36035600247160831]) (.w [1776377798878916, 36400421359326387, 65019207791673343, 45148301813527052,
  64570793543794539, 28854774051374283, 2028866219127627]))) (.s 4 (.s 5 (.s 4 (.s 2 (.w [1897278991139337,
  29316623907368794, 56919464279473132, 9935324507537407, 65107308476662736, 29108297495253509]) (.w
  [56832320718835277, 65701459623578023, 29037552333750271])) (.s 0 (.w [56820084876977986, 28975979682594815]) (.w
  [66280967175079040, 9622090318374238, 56898151804684389, 37211478514073117, 9743940764827647, 66470221109973204,
  28999876551316749]))) (.s 4 (.s 1 (.w [65418857519025261, 37019464648957647, 28922814178278074, 1671396290575773,
  9616176133921702, 1883807015763967, 56674516214190673]) (.w [1854959015823362, 56794456043589764, 2207144256905636,
  37114702190346239, 65344271558717375, 28926687520535957])) (.s 3 (.w [28976224013886234, 28880203483265538,
  65791842485863005, 37173841506589172, 9570071572792170, 56766692648911412, 1988672937263103]) (.w
  [66102919009598490, 66026090218438897, 56662859961070501, 2100851389090420, 37067079592968191, 28836258827428146,
  56623407740887415])))) (.s 5 (.s 3 (.s 5 (.w [57654060647870959, 66656518429950254, 36028865738440703,
  67319936098321243, 3116772913591187, 28946321284558062]) (.s 2 (.w [9554828784610200, 2551285100695757,
  57672752794165965, 45104943812921379, 9509263751774207, 2459061977562836, 28893119610123155]) (.w
  [45276239564374015, 28787190978802293]))) (.w [9481516307168485, 28988971905965802, 67076052636316909,
  57667942182608147, 2693610093649073, 28783358989303807])) (.s 2 (.w [2358733683507099, 36934453412478413,
  9326057626796031, 28618721225525527, 67110891476843790, 2225004327878631]) (.w [9285513135521791, 2074234007049994,
  45330734582449670, 2426281424240219, 65304945515532810, 28585191851244046])))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [29307158605199003, 1521036898074623]) (.w [9724456328333693, 29961288650190596, 1750078914035711])) (.s 5 (.s 5 (.s
  1 (.w [38182140881925549, 38241980482839802, 1432919016033944, 64230720515604479, 29274851399292349,
  31298423144592167, 58141900289665473, 29180980849893164]) (.w [38320043734009518, 31398686622978267,
  47514506928908111, 64151212081020927, 1447624662014966, 38350654824540988, 29267139601544405])) (.s 1 (.s 3 (.w
  [9408464869219967, 29188395178845079, 64287070486527999, 38217176542319614, 1703123551359784]) (.w
  [31060379631013466, 9532066451005357, 64324247723442175, 29095296775623197, 28882259091146417, 38178648361717051,
  1816867142578445])) (.w [31202974626644076, 29062772381712383, 64254376774606014, 31414353172956483,
  38102903307642053, 1580512408537119]))) (.w [9395120700915711, 30982246357267517, 64408642058629588,
  1942404388964504]))) (.s 4 (.s 5 (.w [1790632278216068, 66968024291566607, 37471491151016222, 29123382960193535])
  (.s 5 (.w [1949643753733281, 54184177042355019, 29038256963936196, 9436970862247935, 54097518318449453,
  1796629143006856, 37398495711954242]) (.s 0 (.w [9253469299028102, 63059259595685887, 28961002701071985,
  37071208486051563, 37275125428318672, 30019693952928425, 1973579565497498]) (.w [63137004615199563,
  2001555599027266, 30228119439383361, 9209406551818283, 37264991685967871])))) (.s 5 (.w [28086891080679195,
  38278472564678646, 37839551659444822, 67330999741207647, 1894390334958540, 28905748377370623]) (.s 0 (.w
  [67418067665979003, 9229919078842367, 28576884523937571, 66358413187598502, 2108548464637176]) (.w
  [31460326637803861, 37111757861141887, 2372542909761726, 37517200498137608, 1987455126429286, 28571429436657816,
  9276923200929791]))))) (.s 3 (.s 4 (.s 5 (.w [36349940145222663, 1459728050971449, 29240274790121471]) (.s 1 (.s 4
  (.w [37125605473311240, 1692680959612021, 64971034083451875, 29495086609858559]) (.w [21290943988640670,
  1691136688885133, 30460252022057083, 39520228325522806, 9287371379081752, 29922109899935682, 36782855837188095,
  29138256043908132])) (.w [30723654952468923, 1769214535214044, 21220653683715127, 39800809421431612,
  9388188132751507, 29433926275563519]))) (.s 5 (.w [9661771247935086, 64454883448717311, 29656856570954099,
  30895727885731017, 29044326066360177]) (.s 5 (.s 4 (.s 0 (.w [1952069997483263, 30706407096019511,
  28890973689872383]) (.w [1631765820157293, 30762480091463632, 1894391016301981, 64685169656227336, 9285925452382207,
  28680762400896646])) (.w [9264278817210367, 30771210010428770, 1880118443183978, 64636545103352936,
  28561477148851137, 28778790777302477])) (.s 4 (.s 0 (.w [30364393363638228, 28690035056873194, 9037692678303502,
  39402104290560517, 2012106278830079]) (.s 0 (.w [39595888349932871, 9140240161701887, 1929231685060341,
  36521608708625916, 30434551102376591, 1826859806491549]) (.w [30516739323514076, 39533078602851745,
  9220435791052799, 36527046472632369, 1866711820421801, 21422609817267465]))) (.s 0 (.w [39621108600974052,
  28385933064909921, 9169804919205406, 103560251441151, 1939284994682605, 36412944739589253, 30725786158708913,
  36130852894083394, 2130108291703063]) (.w [58342835748863, 64793889354300371, 1940390230818807, 30578244164383002,
  36519536982960043, 9172057170873100])))))) (.s 4 (.s 5 (.w [29081120482000895]) (.w [37162457614663112,
  65007185296197812, 30232244257322460, 28968076942770175])) (.s 5 (.w [28902312403533823]) (.w [9184907821580287,
  2261018244683501, 28701680763138794]))))))
theorem root30 : check ⟨false, true, true, true, true⟩ start tree30 = true := by decide +kernel

end Cover

namespace Cover

set_option maxRecDepth 100000 in
def tree31 : Tree := (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.w [9975594120904703, 29434690419043781, 30503544953388325,
  18325850157007958, 27022972967861396, 1665875693498058]) (.s 5 (.w [30300412835038486, 1494170791943346,
  9776857394184191, 30759250159690106, 1834373374091290]) (.w [9645460768815415, 30330929030468699, 46067071545534905,
  1962834414010367]))) (.s 5 (.s 4 (.s 4 (.s 5 (.s 2 (.w [66821310891597904, 1809864858796031]) (.s 2 (.w
  [10122259105441819, 67230191135219165, 29319324961339431, 1892671828262911]) (.s 1 (.w [29444856392299176,
  2718474323089537, 36206711744233471, 9693952257809767, 1924182532469764]) (.w [29356445999191270, 36170442581821148,
  36135312207904767, 18312972132446418, 67305300445466752, 2143239046411767])))) (.w [31164420967516043,
  29218229939990238, 9694390836283887, 67397795938979101, 1863672209080319])) (.s 1 (.w [9800436125493095,
  36159982500052991, 2758129069123837, 66737882468666833, 1930842068015889]) (.s 5 (.s 1 (.w [2313662651969603,
  36099784238432255, 18357077631561622, 55432644344880364, 29293337960924549, 67153155182259186]) (.s 2 (.w
  [2073266613125119, 67166695287623300]) (.w [36081642296573951, 18359856831960795, 29334987027678296,
  29392222671511195, 2329257134852327, 67264618843385528]))) (.w [29188908865225056, 3095471940264820,
  2021864444526591, 67478819205103060])))) (.w [2386435652214313, 36048175911403519, 29541343288587482,
  2655541435263359, 55379520028795819, 67482184568766858])) (.w [9788114154026672, 31145730576476539,
  2077321062252543]))) (.s 4 (.s 5 (.s 0 (.s 1 (.s 5 (.w [1626590014341119, 57210614574562223, 3604891844953767,
  29318953102740196, 18187116910469355, 1407817814447742, 66508782505326700]) (.s 4 (.s 2 (.w [66722491817271484,
  3657183252490529, 1710702653865983]) (.w [18300958727471103, 66701598269143478, 1882507608146574, 9891018560276273,
  57005013701350953])) (.w [66655972870719251, 3717312479353569, 56788208702141466, 29297750626037885,
  1905934687272959]))) (.s 2 (.s 5 (.w [66838695273963743, 29485270983677113, 3721847690082408, 18187846468763647,
  54537364090136113, 66601680518024342]) (.s 5 (.s 0 (.s 0 (.s 4 (.s 3 (.w [29262019624418253, 1582561827221547,
  1626038887328010, 3884028716035199, 54488566457171967, 66886248786733245]) (.w [3830137108419778,
  66772653960069119])) (.w [18396891116994559, 66790454163342780])) (.s 3 (.s 3 (.w [46043325379278028,
  29436226374431964, 18327453023135342, 66635766045142243, 1752552815198207]) (.s 1 (.w [66842956874113169,
  1659559925939897, 3773321228183533, 9852861135454207, 18368642332919350, 46011364655010450, 66706614617642364]) (.s
  4 (.s 1 (.s 3 (.s 4 (.s 1 (.s 2 (.w [1669814565208063, 66699679827137173]) (.s 2 (.w [3767339503456689,
  18332432247816191, 46018989903829643, 66733279298285958]) (.w [3737104322144861, 18343839680954367,
  46001191760919118, 66902328309664941, 18322150085587206]))) (.s 3 (.s 4 (.s 5 (.w [29386118406421193,
  18286596356833279, 66713146947874879]) (.s 4 (.s 5 (.w [9836185612370289, 1670438407856488, 29375316161075399,
  66879857086932869, 3791461199522538, 46010232295391231, 18340921954134209]) (.s 1 (.s 2 (.w [46038682158759935]) (.s
  2 (.w [66862539905578925, 46030848138412031, 3741502050320627, 29368930291161851, 1658843499170129]) (.s 1 (.w
  [9856819175484806, 66909131522812436, 18348912818810661, 3765897670585893, 46016417048297471, 29355655634154754])
  (.s 0 (.w [18339853951303679]) (.w [46024044910215167, 18346980036377551, 66908238046216350, 3770845215407110,
  9853102703281184, 29349954393953735]))))) (.w [9858105920197334, 66915178505151802, 46016898084634623,
  18349104191917524, 3747342771232791, 29339582280993178]))) (.w [29371002714935276, 46035869794387665,
  1647480735268863]))) (.w [3788505117329467, 29303161184058914, 18367685339381759, 66748741604304243])) (.s 4 (.s 4
  (.s 5 (.w [3700815389525853, 66720427157749759]) (.s 1 (.s 5 (.w [3727962893451263, 66789627084557936]) (.s 0 (.w
  [3726384712370349, 1690523411298935, 29342947859680472, 9858807316119206, 66926860961686378, 66834020464366641,
  46074622445092863]) (.s 5 (.w [3746517152169983, 66833469034249373]) (.s 1 (.s 2 (.w [46054556357885951]) (.s 2 (.w
  [3737790775009765, 46028236798296063, 66871612318212940]) (.w [9855863755930630, 46025762897133567,
  18355288580548673, 66925899127061709, 1674357495698955, 3778061362128198]))) (.s 0 (.w [3751602870116724,
  46026931128238079, 66944865620510798, 9851112881682616, 1685846227552666, 3792079773888432, 29329478500071438,
  18351335497295754]) (.s 4 (.w [29343356087769727, 18351229170130806, 66904939507544932, 9859217274116110,
  3766722198781498, 46021021253238783]) (.s 3 (.s 0 (.w [66938680859705907, 9849187259185731, 1683441795958132,
  18356147247649892, 46030641979981823, 3791942786880964, 29339168454834759]) (.s 2 (.w [46051945017769983]) (.s 2 (.w
  [66876214211510271]) (.s 2 (.s 1 (.w [46021227411668991, 18358257955535874, 3777305168429496, 9850293064905241,
  66900954005548621]) (.w [46031191735795711, 29339852887609966, 3783627176765244, 18356667680478799,
  9852827704968876, 66931740274323042])) (.w [9848669247373311, 46014430908477168, 1692923374912871,
  3765624029298307]))))) (.w [3771805919608831, 66863774145251914])))))))) (.s 0 (.w [46051670139863039,
  9889031902414636, 1687634026874477, 3778817338180454, 29340615174141309, 66836563758541664]) (.s 0 (.w
  [18351901230757706, 9852419785674706, 29345630005710112, 1683710703431200, 3778199052796887, 46046791057014783,
  66937925116115122, 46009698464204974]) (.w [18352464964317206, 29339650243782169, 3778541812748210,
  46039025756143615, 9848970702950753, 66930434584367099]))))) (.s 0 (.w [3791118106463692, 46039369353527295,
  29384045845697063, 18353480151620239, 9837423073971407, 1692371483188310, 67014821798617334, 66761728126392450]) (.w
  [46030268761516207, 29344222440847049, 3763356658217728, 1682527668404223, 66904874270647282]))) (.w
  [54448656942667214, 29312721657011714, 3782045637523675, 18347206935314431, 66749223329490494])))) (.w
  [18382322587926527, 66731286795702430])) (.w [3777569376771405, 66740080928096255])) (.s 3 (.s 4 (.w
  [46061084708175871, 18350738008796428, 66908650555537714, 3801081316225680, 29324130324039566]) (.w
  [29312388833661766, 18365417596649471, 66776506149051181])) (.w [3820394965610839, 54435858618515455,
  45834178563755947, 29386320339172927, 9837356191107199, 66785304335767981]))) (.w [29225912419483647,
  66821603374500862])))) (.w [3824640769765856, 66790314865590271]))) (.s 1 (.w [67076943936075553, 1696017443924271,
  3740814920176470, 66915179980074218, 9877764550598071, 18353735285604351]) (.s 1 (.s 2 (.w [1632225011433471,
  66738024765588327]) (.s 2 (.w [29397727841118722, 46021661346654997, 1649679758524415, 66958544727522517]) (.s 3 (.s
  3 (.w [29397312389836276, 1680718158236199, 9831008341852159]) (.s 4 (.s 1 (.s 3 (.s 3 (.s 5 (.w [29400133437283038,
  18295598608285695, 66686964700781953]) (.s 4 (.s 1 (.s 2 (.w [3717724878725398, 18334461120461803, 1688231384973311,
  66782416393487357]) (.w [3749679342223383, 46005880245072092, 1687682939619712, 66887416150323500,
  18350368031244287, 9865752376981281])) (.s 2 (.s 4 (.w [3745625555990492, 9867683486004555, 66898892507480480,
  18340739271449521, 46007759883389370, 46005490651496447]) (.w [1699363940204543, 66788533796881887])) (.s 4 (.w
  [46006565951892057, 66914422344037867, 18345007912058879, 66887347653921349, 45989651126954220, 9861643565810093,
  3746244308694220]) (.w [9856228389814271])))) (.w [9834444315688959, 66772460815693770]))) (.s 4 (.s 2 (.s 5 (.w
  [66693282964439039]) (.s 4 (.w [18353172743877732, 9859355942397158, 3757720239554433, 46004940895682559,
  66907482807933793]) (.w [66779388468789247]))) (.s 1 (.w [3743357817779273, 18350161872814079, 9854344983618331,
  57092759768835285, 45990630563184915, 66896418908060367]) (.s 5 (.w [3678001493895040, 66704965275484159]) (.s 4 (.w
  [18351120011481484, 9861227969105142, 45979108737781470, 3755521487686552, 46002535713996799, 66907551372117618])
  (.w [9840491629641727, 18361155993145117, 66795747221081438]))))) (.w [66734171053096959]))) (.w [3755375825717673,
  66742005073444863])) (.s 3 (.s 3 (.s 4 (.s 5 (.w [66778909284024407, 9893130748821503]) (.s 4 (.s 5 (.w
  [66843436655362194, 9876912952311807]) (.s 1 (.s 1 (.w [46018753510506495, 66915522471204850, 18348770234297392,
  9856122000149294, 9859888438632267, 3762942675138898]) (.w [66833471396057525, 3750778637164073, 46016414381599736,
  9860832594755583])) (.w [66850238790965831, 46021065257007273, 9858427413069823]))) (.w [1685638469462725,
  9853891927605247]))) (.w [9828671879643135, 66757129547260234])) (.s 4 (.s 4 (.s 5 (.w [29387540628766719,
  66731316109887305]) (.s 4 (.s 5 (.w [29380393803186175, 3674786835332130, 66820365807961941]) (.s 1 (.w
  [1688510401645324, 9857654389088930, 3767547072709123, 46017516559925247, 18349922471184558, 66920058015868986]) (.w
  [1692026730599042, 29376617074288286, 3724116063547422, 46017791437832191, 9854356855297575, 3782320509205833,
  66897999046451976]))) (.w [9840835227025407, 18355295636501426, 66835672560324910]))) (.w [9834306876735487,
  66765994410276937])) (.w [66757260797280255]))) (.w [3778190791647161, 66765713292918783]))) (.w
  [66816290827796479]))) (.w [66814366682447871])))) (.s 2 (.w [29505125447497027, 54442208938957067,
  1612296363180031, 66771834028478168]) (.s 2 (.s 1 (.s 3 (.s 3 (.w [29470418056761874, 46009030952170151,
  66954074099898540, 9827847245922303]) (.w [29399787601277094, 1673816745688528, 46029542468354047,
  66785507384803171])) (.w [66825774115586047])) (.s 3 (.w [9871071796789247, 67070004236774396, 46023734200073522])
  (.w [66841648314712063]))) (.s 3 (.s 3 (.w [9820288103481343]) (.w [9849837478477823, 3762048293629247,
  46014460970470934, 66962870621364656])) (.w [66847695628664831]))))))) (.s 0 (.s 5 (.s 4 (.s 3 (.s 1 (.w
  [3743771845066893, 66795607184906206, 1750491230896127]) (.s 3 (.w [29417864035714367, 1722178806480895]) (.s 4 (.s
  1 (.s 3 (.s 4 (.s 0 (.w [3777512253419129, 1715994053574655]) (.s 1 (.w [3755317260842833, 66866043988070158,
  46035271555795745, 1699844976541695]) (.s 3 (.w [9850496424553348, 46018547352076287, 18355867540244613,
  3780328632481667, 29341161002924121, 1682896960969454]) (.s 5 (.s 0 (.w [29301924196738570, 3773319877242709,
  9815715282669361, 1713474804091007, 66984379112425972, 46067681777942527]) (.s 1 (.s 4 (.s 1 (.s 2 (.w
  [46042118132596735]) (.s 2 (.w [46039094475620351]) (.w [1685983913873445, 9848654877249531, 66936481833286705,
  46025900336087039, 18353200897416990, 3790293740037195]))) (.s 3 (.s 0 (.w [9846512988099533, 66941223079363917,
  66874427734749891, 1683648362188301, 3771258254688368, 29336004945626665, 46041018620968959]) (.s 3 (.s 2 (.w
  [46034146673295359]) (.s 2 (.w [46030573260505087]) (.s 0 (.s 2 (.w [29338487197094567, 3791049329390940,
  1684404609114145, 66938749110814692, 46041430937829375]) (.w [9844678944679154, 1688939060117100, 46021296131145727,
  3793798913452135])) (.s 2 (.s 4 (.w [46018066315739135]) (.s 5 (.s 1 (.w [29343700448689833, 1691273322370080,
  46037994963992575, 3779710676428245, 66921981978671704, 9850297664675335, 18357592952136653]) (.w
  [29338340889952705, 1684539358072560, 46038338561376255, 3785551803672651, 66933320675333433, 9848166479497981,
  18357659495704785])) (.w [46023082837540863]))) (.w [66923012570803168, 9851758320420009, 1691758287283963,
  46039369353527295, 3794348301461139]))))) (.w [9846308672232897, 66942666518468958, 1688038588663884,
  3788781862960448, 46043286363701247]))) (.w [9846240879458074, 1683712447674469, 66930434382241305,
  3771258385634805, 29330985591355020, 46051945017769983]))) (.s 5 (.s 3 (.s 2 (.w [46057854892769279]) (.s 0 (.w
  [3777650094577302, 1692835589914623]) (.s 2 (.w [1675449562300415]) (.s 0 (.s 2 (.s 3 (.w [9844319964230750,
  3792149095642239, 46041018620968959, 66932289956525599, 29335867937684087, 1694235547740680]) (.w [9844323316323388,
  3785345988005247, 46041087340445695, 66939299375992391, 29337241334170818, 1693136988291617])) (.w
  [9843996322955263, 66934832535013262, 1687917618681650, 3791118762677875, 46041909137127927])) (.s 2 (.s 3 (.w
  [9846453832449951, 29335454722732873, 3785620753535702, 46040743743062015, 66928098077390799, 1691761234883653]) (.w
  [9843854761390539, 1690246946808405, 3790087583983152, 46034558990155775, 66917034389351234])) (.w
  [46046032656800775, 3787682720862046, 66933526854327870, 1685373851649310, 9843377847664639])))))) (.w
  [46046310020677631, 1704271955793683, 3816888746966769, 9828730520381933, 66954418023000647])) (.s 2 (.w
  [46056480503234559]) (.w [3798608970603008, 9830381648747097, 66942254233580415, 46045760264863743,
  1702416660956766])))) (.s 4 (.s 0 (.w [29337112343913450, 66942666121756716, 3777099173312056, 1683714653842348,
  46054556357885951]) (.s 3 (.s 0 (.s 3 (.s 5 (.w [3770156801761728, 9846580835183642, 29345420669064872,
  1688113796071469, 66919439286673477, 3788643971742796, 46043973558468607]) (.w [9835919935935461, 18373821694598735,
  57053040159956183, 3798951261883040, 46036826732888063])) (.w [1687272718264224, 3790018596011027,
  66942597741426959, 9845471463697495, 46043767400038399])) (.s 3 (.w [9845294248242422, 66940811044540934,
  29342530627302344, 3788986714410001, 46037307769225215]) (.w [9857263331940767, 3777991677938102, 9845294573308394,
  66931465208862138, 46044179716898815]))) (.w [29335451968718551, 18358845893967403, 3777511229699003,
  66924112093587453, 9845407424786392, 46055793308467199]))) (.s 5 (.s 3 (.s 0 (.w [1695058280408331,
  46052082456723455, 3819774089403136, 29319860011779815, 66950844131629022, 9823278040139156]) (.s 4 (.s 0 (.s 5 (.s
  3 (.w [3793455178757000, 46041843254689791, 1690730297752228, 29335802671048047, 1701223068156927,
  66939436914925267, 9838280734142727, 46054441443880686]) (.w [46050858590166494, 46046447459631103,
  9839237605073588, 29329753860916336, 1692723705799802, 3801563823362455, 29321432964738309, 66945552884940360])) (.s
  3 (.w [1691814429791813, 46042736607887359, 9840543526784095, 29334495744690439, 1701510198469223,
  66950157050561792, 3812146555087086, 46054569358620943]) (.s 1 (.s 0 (.w [9839693738083765, 46042736607887359,
  9832468840413633, 29328309675867484, 1701584755205406, 66930571837171140, 3812283687278462, 66952905239807418]) (.w
  [3807885625917158, 9834351967473319, 29321298427467271, 1694506337442496, 66940192638328383, 29318066969689279,
  46044385875329023])) (.w [3792767270460312, 1700139548794428, 29331127256477721, 66936550429877634,
  9831876466073605, 46064245804105727])))) (.w [66939230567443190, 3778060232697992, 9841245071249497,
  29338475620842558, 46040949901492223, 3810495095226386])) (.s 0 (.s 5 (.w [29339963694240021, 3781497681135765,
  1691323761426431, 66885152659457398]) (.s 2 (.w [46067406900035583]) (.s 0 (.w [66962870014738993,
  46056961539571711, 9831600453174635, 3816131972447607, 29316903632071064, 1690042360910912]) (.w [66951806246547468,
  3812764706953675, 46051670139863039, 9830573463975139, 29317383619893957, 1698699377506832])))) (.w
  [9829221635457023, 1698627810584019, 46035992371991638, 3808847377056775, 66940399131994984])))) (.s 0 (.w
  [1694851638665447, 46066101229977599, 29308928168776677, 9830843680672282, 3815857168906985, 66973727720798650,
  29321711060972607]) (.s 4 (.s 0 (.w [66963763826111023, 9828946757550079, 29316905173288265, 3810429442440127,
  46055713124623287, 1704549847088382, 46050070785464100]) (.w [9827840322119270, 3814826333472060, 46047615690735615,
  1703915005538547, 66899992017055798])) (.s 0 (.s 1 (.w [1700692407952394, 9829955077582671, 29312091950433278,
  3819842907803606, 66950019619578939, 46049814713991167]) (.w [1706463470667651, 29326661398601480, 3821492077307559,
  46054899955269631, 9830639313695327, 66970223113993083])) (.w [9824750162771093, 3811390344339465,
  46046447459631103, 1703640875553774, 66889546689776815]))))) (.s 0 (.s 3 (.w [1712580357055723, 29311818103883439,
  66948438889696603, 3826371110380368, 9828918113121519, 46060809830268927]) (.s 1 (.w [3810426300697249,
  3833861779610950, 66968711267625542, 9823085209070911, 1710315079830912, 29313466722482518, 46051326542479359,
  46072429856629195]) (.w [9821318895632383, 66986715982134153, 1709499954526502, 3828571339275752, 46060657135902701,
  29305224016440065, 46068839010124378]))) (.s 3 (.w [1702342373385657, 29305423002414454, 9829481432357024,
  3820529507048164, 46055037394223103]) (.s 1 (.s 2 (.w [46066788424744959]) (.s 2 (.w [46065551474163711]) (.w
  [1702547334389723, 3821629586088937, 29312090054392907, 66966718328864224, 9826936110529989, 46059641599164415])))
  (.s 4 (.w [1704113941010685, 9838539789149278, 3809877972495474, 46066719705268223]) (.w [46060534952361983,
  9819839276666412, 9822226945419252, 1709554981378740, 66965756266761900, 3834892299503478,
  29301921113052185]))))))))) (.w [9813740690381170, 46067132022128639, 67000115580110930, 1726045223417000,
  3818468350275152, 46048442482676547]))))) (.s 0 (.w [3800876760483253, 1731730813747199]) (.s 5 (.s 0 (.w
  [3800464548353964, 1704792778866687]) (.s 2 (.w [1671395113172991]) (.s 0 (.s 3 (.w [29331284007612998,
  1717162284679167]) (.s 1 (.w [3776825402726751, 1718811552120831]) (.s 5 (.w [9822193485968579, 66989189787486433,
  3832418751827512, 46072217263407103, 29318965100639679, 1703929315334915]) (.s 2 (.w [1703899425669119]) (.s 3 (.w
  [29316579556388218, 1728088681480191]) (.s 2 (.w [66959023410401064, 3830012692066083, 1720117222178815]) (.w
  [3843894928750848, 46073935250325503, 66992075944839730, 29302882744255282, 9817044479773504,
  1716023205150082]))))))) (.s 2 (.w [66902672444280588, 1699363940204543]) (.s 2 (.w [66919235057385216,
  3806510549583309, 1716131492528127]) (.s 5 (.w [9825923100573695, 3842658192151809, 46070815913466489,
  66988365445816678, 1721808056337219]) (.s 1 (.w [3798678373129015, 1737984286130175]) (.s 1 (.w [9820150664527871,
  3808984680402137, 66938955820342425, 1731787970767582]) (.w [66987746615736167, 46084641492978800, 3836816276391065,
  1719246971833362, 9818089080225791]))))))))) (.s 0 (.w [3843139162210469, 1729119473631231]) (.s 2 (.w
  [1695996685844479]) (.s 0 (.w [3843826270791116, 9808740217577607, 66996061506825197, 46076615309918207,
  1722486295398999]) (.w [9807780532607836, 46074485006139391, 3842383113866422, 66987128030233100,
  1721660824929541]))))))) (.s 4 (.s 1 (.w [66939849311940741, 3825341599863579, 46037180948100224, 9827632219034295,
  1729359369745462, 46087129389858815]) (.s 0 (.w [18368968112677722, 3785207485760175, 54414005824913407]) (.w
  [1736207958644705, 67000253500411230, 9806170462924585, 3832418751831079, 46055793308467199]))) (.s 5 (.w
  [3849665086750719, 66999791866832665, 18404956527465491, 46083153022335571, 66859564051979842]) (.s 0 (.w
  [3845956628087348, 1736060140781567]) (.s 0 (.w [3845888503270020, 66902328144498830, 1720460819562495]) (.s 0 (.w
  [46081288234336255, 1726539645894102, 9804545567870531, 3860662689314018, 67001284421275435]) (.w
  [46072148231220811, 46058823014033446, 9803451831681023, 1731556560242122, 3858257623890918,
  67010011882151883]))))))) (.s 3 (.s 0 (.w [3802457044924235, 29287768083260652, 1742279110982903, 66845702948399580,
  54432903681015807]) (.s 4 (.s 0 (.w [66809693920982888, 1771603281597585, 46095100849160191, 29349964221422373,
  3780740986850402]) (.s 0 (.s 3 (.w [3760674749005921, 29303575016550172, 9817976034053959, 1713464525473519,
  66964862608931291, 46050776786665471]) (.w [3838052220463084, 9818301493417931, 29306120355087146,
  66976407320154914, 46077989699452927])) (.s 3 (.w [3761087037522527, 29303574193497436, 9817430456151976,
  1713188901763331, 66965481121624744, 46045347948003327]) (.w [3838052235537393, 9817619392502780, 29306188087330009,
  66976338648344583, 46072354702360575])))) (.s 0 (.w [46075859395674111, 29318704095807420, 3769608408401430,
  1697888287478567]) (.s 5 (.s 0 (.s 1 (.s 4 (.s 3 (.w [29340145883284513, 1679916328288255]) (.s 1 (.s 3 (.w
  [29324478329065107, 1679778889334783]) (.s 5 (.w [29315227814781005, 3806374072464347, 1697027477995519,
  66894292381906633]) (.s 0 (.w [3862724087705674, 9815187036187874, 67003277194122729, 29290036948136403,
  46083349818638335, 1719319952178585, 46105289310283949]) (.w [1716424181291977, 29291546227016207, 3833172840032256,
  1725824405153952, 46087404267765759, 9814079072798201, 3857981550008787, 67007056629815287])))) (.w
  [46056001737132264, 29314294002947901, 9820671876166660, 1737316276617315, 3835991644030471, 67020731730184714,
  46112211998867455]))) (.w [29298366723461605, 1688781140787199])) (.w [66920469931845193, 46063627328815103,
  29324812196314521, 9796954320867928, 3864166193310272, 1672243180137022])) (.w [3855094577111867, 29313396984242314,
  9814436972539166, 46086442195091455, 67007606321754976])) (.s 1 (.s 4 (.s 0 (.s 1 (.s 4 (.w [3858600810372022,
  29285361621262839, 9808184710016437, 1724817135821779, 46094619812823039, 67003964157852035, 46080415122194088]) (.w
  [9801702916304789, 46089970753786573, 29280842703560479, 66985753208834875, 1708847227994111])) (.w
  [3839633550803032, 29266947068542854, 9791324012374172, 1739857706542654, 67032070354515268, 46077714821545983]))
  (.w [9813753624245149, 1711954450289018, 29311607114375602, 66941085913501171, 3827057866534686,
  46067750497419263])) (.w [9794019143772143, 29269626639465753, 1711389848633343])) (.w [1767547575853595,
  29227366329236964, 9805889904374473, 67060520159958332, 3837090679634305, 46098193225613311])))))) (.s 0 (.w
  [66831959144891374, 1736849188549453, 3827608384653254, 29251071954372126, 54404728695554047]) (.s 0 (.s 1 (.s 4 (.w
  [29305084071860782, 1711950455269590, 9815638655253848, 3806991947110792, 66977094714969583, 46075515798290431]) (.s
  3 (.s 4 (.w [29270115234284696, 1750308790269928, 3919623297387077, 67069247470232452, 46132003208167423]) (.s 1 (.w
  [3909179340181183, 46129185709621247, 67042722046456269, 1745117164046121, 29253694043406585]) (.s 5 (.w
  [54414101165140282, 29272138282530273, 3857776581928603, 1716887406772223, 66907554345779212]) (.s 4 (.s 3 (.w
  [46122038884040703, 9776689526851323, 3902855744583877, 29257121262474051, 67054404279849102, 1759789995241359,
  46136406517566189]) (.s 1 (.w [29260555399383454, 46130628818632703, 3911102043431351, 9780330601472123,
  1759926435581126, 67068010733776160, 9767719271792120]) (.w [3918661481583298, 46118550639023548, 67088764084574576,
  9780063331060681, 1760135727205065, 29244753099499081, 46135851498864639]))) (.s 3 (.w [1749347019709849,
  9776487729303345, 3913094998593327, 46117920521108382, 29246881840734270, 67086358834359799, 46137225888399359]) (.s
  1 (.w [3927319859060167, 1759309679068106, 46132346805551103, 9770231743047675, 29266051790288959,
  29229075209572150, 67067461028832831]) (.w [3928694169139340, 9767206293697550, 67094261572102992,
  29238429074041998, 1749548353775050, 1770902928624470, 46136744852062207]))))))) (.w [3908212029958816,
  66939161252200447]))) (.s 3 (.w [67096735309571151, 3968550559932993, 46133377597702143, 29253694339968627,
  1765682308201552]) (.w [46129185709621247, 3941338125423065, 9759285190440554, 67097491290945723, 1780599928737799,
  29232659449439774]))) (.s 4 (.w [29305081577943134, 9815706650964156, 3848635724348608, 66972009524205292,
  46077577382592511]) (.s 1 (.s 5 (.w [1726516829068724, 29305717971996308, 3859014519931090, 46093657740148735,
  67006371996048164]) (.s 4 (.s 1 (.s 5 (.s 3 (.s 0 (.s 4 (.w [9803427378389974, 29286253328541151, 67005132429594009,
  1725908486649385, 3866228290630159, 46094551093346303]) (.s 3 (.s 0 (.w [46096956275032063, 9796919134919936,
  3879423193695455, 29274780457521289, 67017089853186501, 1729630640615931, 46113957387236180]) (.w [1731144918424435,
  3882996848591053, 46088816274884763, 29283576907987185, 9801824430648599, 67012142177671348, 9794775826939707,
  46098330664566783])) (.w [3883406349828095, 66950911526916981]))) (.w [9795878019999502, 3860524499132629,
  1750301492371589, 29299376821477467, 46076409151487999, 66955654574901218])) (.w [3875503610003455,
  66954759438297641])) (.s 3 (.w [9787834874638964, 1741846989839836, 67043408866091099, 3894540501728469,
  46102522552647679]) (.w [3896531769884671, 66988363005915447]))) (.s 3 (.s 0 (.w [3893852503395775,
  29280074601971617, 67043546255572066, 9781268739703454, 46118946507587583]) (.w [67005750926476789,
  1755511463066208, 9794646671347159, 18381170642183523, 3827607431079045, 46113036632588287])) (.w [3908626397790207,
  66989462926214624]))) (.s 3 (.s 1 (.s 5 (.s 3 (.s 0 (.w [46116403886948351, 29277320894784811, 3881621521914980,
  1740206973992375, 9787833044410986, 67025885811852984]) (.w [9789089461043199, 1758272769559420,
  66935383912513973])) (.w [3890827384503756, 66934694486212607])) (.s 3 (.w [3897976683955472, 67037293185009446,
  9780308706027212, 1743435617283481, 29262750724189169, 9791875924971231, 46115029497413631]) (.w [1765017850793885,
  9778981331148049, 3888768876078961, 46106439562821631, 67044783933048911]))) (.s 3 (.s 5 (.w [46116129009041407,
  29282338895137040, 3882102389232542, 9788103747897435, 1742264771548889, 67042378463982002]) (.w [1751541295228966,
  3903611500850040, 9782335017339974, 67048769265984596, 29257460899984521, 46124444065726463])) (.s 5 (.w
  [29270602910293104, 3878255821576927, 46121076811366399, 66951740355893748]) (.s 4 (.w [9777888186335231,
  67056672217411093, 3912202144559446, 29254576575935509, 46112590239749702, 1749280104886265, 46132890417032549]) (.w
  [29248527750965995, 9769210775113238, 3924708419044424, 1770852011085456, 46132484244504575, 67058183931118703])))))
  (.w [3924636344289820, 66958333986209791])))) (.w [29258575908245536, 1771244766751249, 3934740483690194,
  46128567234330623, 67058321388109429]))))))) (.s 0 (.w [3872345496860583, 54361366705733631, 67180505005923528,
  29256441550743735, 1756258276830815]) (.w [54369143616584453, 29222798292198915, 3936116162610714, 1751247145140223,
  67077290594653606]))))) (.w [3905046578652549, 57082319995900557, 66890301704241151])) (.w [18428776954200063,
  66884530859667651])) (.s 4 (.s 3 (.s 4 (.s 1 (.w [56997796049566414, 3819909684344296, 1777910302113791]) (.s 3 (.w
  [9806338049703935, 54422784535552709, 1748828427378074]) (.s 1 (.w [67090688199108025, 3858668547784866,
  46076202993057791, 1765297559639738]) (.s 0 (.w [3907871687035697, 1786455906558966, 54386999070556159]) (.s 3 (.w
  [3915567309687549, 29284881633053619, 46116472606425087, 1746313829764177]) (.s 1 (.s 0 (.s 3 (.s 4 (.w
  [46079845125324799]) (.s 4 (.w [29291268659278112, 1783069406182926, 3899074968785024, 46102041516310527]) (.s 5 (.s
  1 (.w [29264814267053772, 3908697677606533, 46157084903496334, 1761587906398458, 67067048717967270,
  9767717703778303, 46120692950471926]) (.s 0 (.w [3930480557218877, 1782945986263341, 29262757282789255,
  67067460981693499, 9767118332564088, 46132209366597631]) (.s 4 (.w [3926768793332367, 1772830305599808,
  29271820933788092, 46121970164563967]) (.s 0 (.w [3931923872958933, 1768103777014889, 29232654272960807,
  67092131177857777, 9767484233846610, 46147258932002815]) (.s 0 (.w [3939964108445676, 1768035204310872,
  67092474772205416, 9763844998494202, 29238425530592130, 9761124172263112, 46144922469793791]) (.w [9764752493170726,
  9761892143232561, 67092406251153272, 46140559432856750, 3941614198381035, 1765640316455289, 29238977974509935,
  46144097836072959])))))) (.w [46114204863692799])))) (.s 0 (.w [29259116677116456, 1767551744712076,
  3914262752156511, 67067048586559448, 46143548080259071]) (.w [29231350724539547, 3947454060086967,
  46147190212526079, 67093368517150594, 1770637199613453]))) (.s 3 (.s 4 (.w [46070774154395647]) (.s 1 (.w
  [1773737785644517, 3925189445389021, 67078524655852569, 9762624322415331, 46130903696539647]) (.w [9766337882081415,
  3925395411359307, 67078730825947418, 1762807118195785, 46131316013400063]))) (.w [67086565852205733,
  9767050719122528, 3924020429404521, 46130903696539647]))) (.s 0 (.s 3 (.w [3937008180781708, 46154611916013567,
  29231494775096228, 1777502406727040, 67092680745287572]) (.w [46154749354967039, 1777980491044601,
  29229500345554651, 67094673617665791, 3939413411869503])) (.w [9768402107861924, 3925738427167598,
  67111097750571438, 46112555596251135])))))))) (.s 0 (.w [3962642906008261, 29195682941396064, 67054198258781406,
  54367808817684719, 1809589980889087]) (.s 3 (.w [1783614018682879]) (.s 1 (.w [1803336508506111]) (.s 0 (.s 1 (.w
  [67031658529927931, 1795846085541887]) (.s 3 (.w [29266273508034657, 1780659081183231]) (.s 1 (.s 5 (.w
  [67096393340228904, 46152922829043836, 3938383568256356, 29233617477922433, 1768839331184639]) (.w
  [46161140266303487, 1794581578083754])) (.s 3 (.w [67090688218013748, 29243196440590469, 46152803176459005,
  1773718414032895]) (.s 4 (.s 0 (.w [3964977461188284, 1797789184434775, 29204421442530843, 67092681202631818,
  46148230809068239, 46171173309906943]) (.w [3962503668184818, 29232323738091929, 1771954506343910,
  67095292783105303, 46148728232253914, 46168424530837503])) (.w [1839482953269247, 67021834710393952])))))) (.s 1 (.w
  [67027054709582915, 1787462309380095]) (.w [67105189099715996, 46162773926184388, 9755485636919295,
  1771538111733588]))))))) (.s 1 (.w [3737723835345616, 1869545607206596, 46042186852073471, 54356225316701062,
  66922120971632412]) (.w [3965184642294310, 54338414400503807, 46153624318079484, 1820335858494340,
  67189096489204030]))) (.w [67082718268003405, 4065170388212177, 1903804383494143]))) (.s 5 (.s 1 (.s 0 (.s 0 (.w
  [66909132511314905, 1738753895501766, 3721436079189527, 9845263537267759, 45976836554903548, 57073731716386916,
  1670982796312575]) (.w [66908444404861910, 1664866762883071, 67079899894236178, 9847828125398578,
  57064593606438458])) (.w [1725307222986315, 57036826318082571, 67355190010615866, 9851005709582335,
  45971413610844102, 66787704455140144])) (.s 3 (.s 1 (.s 4 (.s 3 (.w [9855541195046911, 1701075868745988]) (.s 3 (.s
  4 (.s 5 (.s 1 (.s 0 (.s 3 (.s 0 (.s 2 (.w [1660056399511551]) (.w [9852103271890343, 46000130532311039,
  3753115914397916, 1701526406869034])) (.w [9844546078769151, 57049194750058496, 1743494006325810, 45980934368093861,
  66853606860413082])) (.s 4 (.s 0 (.s 2 (.w [46029405029400575]) (.s 1 (.s 0 (.w [3744941446978611, 9864315478677600,
  46000195793348511, 66876902268924057, 1693247906775039]) (.w [9845762300213053, 45973329936383999, 9856309786719467,
  1705920974260901, 3760538520678022, 57057300655231813, 66959777966878514])) (.s 0 (.w [9848730236746369,
  1692032385163359, 1681640880904055, 3780604523331179, 46010782051205119, 66917240499277608]) (.w [9854888537079344,
  9833096558082958, 1707909217885819, 3785552137221597, 45981576273592319, 66914079498686720])))) (.w
  [9834306876735487, 57047958144595305, 1727756012726819, 45980798780130080, 66867007222139311])) (.w
  [1734685751246847, 66836292845101177]))) (.w [9844133761908735, 1735603660682472, 66836772357646199])) (.s 4 (.s 3
  (.w [9856348854068384, 3787268756816352, 1686797529186304, 46018135035215871, 18353626901307855]) (.s 4 (.s 2 (.w
  [66864944217325567]) (.s 1 (.w [46016142170390527, 1687907254729723, 3773938311939524, 9850700166877703,
  9847523654851111, 66919714317861128]) (.w [9828796539298367, 3792698233014210, 1687757303738326, 18329221806799413,
  46021296131145727, 66959846449619498]))) (.s 2 (.w [66846252519653375]) (.w [9841657027334934, 3790293513325132,
  1693886937801049, 46034352831725567, 66922806755165344])))) (.w [9826885173247999, 1766589661158201,
  66866389913425126]))) (.s 1 (.s 0 (.s 4 (.w [3801288115718530, 1723574710175905, 66986990612254922,
  9823901304323136, 46009957417484287]) (.w [66956411553803204, 1711527287586815])) (.w [9859505149817106,
  1714365605645765, 45942749769236479, 66900268598084295])) (.s 4 (.w [3819842595584691, 1732160848978157,
  9811619476184075, 66966305975527314, 46007208638414847]) (.w [9807093963948031, 46064168936082042, 1751958651675122,
  66930986155122768])))) (.w [1768014697463807, 66847081813410332])) (.s 1 (.s 4 (.w [46046859776491519,
  3831525136335778, 1753256229306877, 67005202920586538]) (.w [66833264538550271])) (.s 4 (.s 4 (.w [9806190840674544,
  67009118527286419, 1739101003281630, 3831525263535416, 46023014118064127]) (.w [9807229005352844, 67009049389528762,
  1738143121606535, 3834892504239095, 46053388126781439, 66890851933492865])) (.w [66859377939709951]))))) (.w
  [1783751457636351, 66906455777816044])) (.s 3 (.w [46038247826518757, 9840835227025407, 29375728914574566,
  1753628908382195]) (.s 4 (.s 3 (.w [9806338049703935, 3727070167698273, 46024933496876963, 66925967907962762]) (.w
  [9802269807484314, 3772768860871977, 46055930747420671, 67041210865874874])) (.w [66931739548712959])))) (.w
  [3902711394167665, 66907481573425151]))) (.s 3 (.s 1 (.w [67022726539629777, 45987155170211007, 56989342926374105,
  1822715400945663]) (.s 3 (.w [45995133625319174, 9806475488657407, 1797201828318753]) (.s 1 (.s 3 (.w
  [46004597298298879, 67174801233736693, 1816822886558069]) (.w [67131233465265492, 46022807959633919,
  1783551539669380])) (.s 3 (.w [67199540292204956, 1749878861365502, 9778965782080695, 46008651747426303]) (.w
  [9795445125753903, 46049471116607487, 67138242815627903]))))) (.w [56958831140435583, 3845404823952861,
  46094344934916095, 67216034167522866, 66937374907449025])))))) (.s 3 (.s 4 (.s 5 (.w [66585603858165149,
  3552937314830024, 29387746787196927]) (.s 0 (.s 1 (.s 4 (.w [1801893399494655, 1722899029120202, 66754099877407473,
  18350055575303274, 3728039517043569]) (.w [1828281678561279, 29309004084517471, 66723589565718816, 3806242354448673,
  1732962309774251])) (.s 2 (.s 3 (.w [1738134689192117, 45945704706736127, 18267522055660213, 29430440972450674,
  18396803788218748]) (.s 4 (.s 5 (.w [9815134142726143, 1776616582647092, 3720956151470368]) (.s 5 (.s 1 (.s 3 (.s 4
  (.s 1 (.w [1760661713453055, 3788578171910808]) (.w [9789639216857087, 46024338879689756, 66974826791600961,
  1751956516001864, 46075208384021310, 3812696449866863])) (.w [46048473210722678, 3852553131762214, 1743166431476302,
  9808880670343167])) (.s 4 (.s 1 (.w [1759699640778751, 3788715602305689]) (.w [9806260426040282, 1738414363832088,
  46053388126781439, 3810772716085838])) (.s 5 (.w [9793075190693887, 1767417228880365, 3802732612637535]) (.s 0 (.w
  [3844167528611839]) (.s 1 (.w [1776604632055807, 3829672056075498]) (.w [67030971032268218, 9790188972670975,
  1747151413804831, 46090559950220715, 3888562694285763])))))) (.s 3 (.s 0 (.w [29306306024791665, 1806360165482495,
  3865272466430735]) (.s 0 (.w [3855164645376558, 9797743279105701, 46081906709626879, 1751955780697502,
  29287561046733707]) (.w [46083814240629555, 3885538370516601, 9789226899996671, 1752774216998625,
  29287006024002422]))) (.s 4 (.w [46037650241945993, 9774589651451903, 3843139296547248]) (.s 1 (.s 0 (.w
  [1777497985253375, 3859015844880789]) (.s 0 (.w [9769848007557119, 46117862127318370, 1761158994868868,
  3924434002469662]) (.s 3 (.s 1 (.w [46103121481906515, 1756488295512498, 3910345349853875, 67062650451803750,
  3873786634785863, 9775964040986623]) (.w [46122634416278423, 1768854205608176, 67048769010711206, 3887804847140079,
  9771153677615103, 3937421178715740])) (.w [67073080906546450, 3858736057679871])))) (.w [67018807132682808,
  9761189353488383, 46101090861053332, 1764584045757916, 3879490997855924]))))) (.s 1 (.s 3 (.w [1740562251286483,
  9786821718310911, 3916462552131235, 46101332090855939, 46030332726213329]) (.s 4 (.w [46047203373875199,
  9803425395143092, 1747417975669914, 3870626843658761]) (.s 3 (.s 4 (.w [9771043572539207, 46060809830268927,
  67021350068747021, 9794266249239365, 1741651141187746, 3894128696426984]) (.w [9758230657366931, 46097574750322687,
  1787218376019989, 1823266553211020, 67105943881379444, 3909934492945673])) (.s 5 (.w [46104927734333439,
  67088489270520230, 9743934158360500, 1785293495629407, 3881897166053888]) (.w [46098055786659839, 67001765087032104,
  9744611923532542, 1792917675987768, 3920242206879613]))))) (.s 0 (.w [29310989025094622, 1817698879143935,
  54401805791199027, 3942852538464802]) (.s 3 (.w [29282817993564750, 1755595020448583, 3895639888282640,
  46083487257591807, 9785431101744591]) (.s 1 (.s 0 (.s 3 (.s 4 (.w [46070499276488703, 3907529403189341]) (.s 5 (.s 5
  (.s 4 (.w [29280969728004639, 1759647125087215, 46095032129683455, 3901137710216796]) (.s 0 (.w [1785813041938431,
  3916258095022361]) (.s 0 (.w [1783201701822463, 3916395500829008]) (.w [29231341530774716, 9760433439244287,
  67081135910982106, 1768584614949939, 46146560596700811, 3943331580758895])))) (.w [9763800693604351,
  67091993563585539, 1794629890011952, 46143405333797542, 3930275003081269])) (.w [67063062764079917,
  9779257414715077, 46128567234330623, 1823080857323797, 3962023316434087]))) (.s 5 (.s 5 (.s 0 (.w
  [3894538905059327]) (.w [1770779117522794, 9754297187295392, 67097560148605008, 29230312973821879,
  46150832344793087, 3946905033201901])) (.w [1782530529666153, 9754017637677927, 67083953596511914,
  29229352292640495, 46134820706713599, 3950134692374369])) (.w [1782453193518582, 9752295563215507,
  67094605019107465, 46124375346249727, 3942506798018231]))) (.s 3 (.s 4 (.w [9796749167468581, 46061428305559551,
  3908971824364566]) (.s 1 (.w [46125268699447295, 1781641250946191, 29274910545927120, 67085327933143201,
  3939826780856288, 9789813277881028, 9768772147886297]) (.w [3938314870284774, 9763044779360255, 1766244831448874,
  67065811506015992, 46137843228557772]))) (.s 1 (.w [1775181245327674, 9743391009013759, 67013859859567394,
  46153624505010490, 46105998642321729, 3919005266452575]) (.w [1774831003201576, 9758427351349223, 67096048177066364,
  29231479414146618, 46149251796828159, 3930961871304421])))) (.s 3 (.s 0 (.w [9755426145825087, 29232317476982872,
  67079074128971875, 1775780782865112, 46153649843339263, 3950133652694485]) (.w [3931579603852343, 46139618840190909,
  9744353081688063])) (.s 0 (.s 0 (.w [54327350564749311, 46156185320575653, 3946837995910161]) (.w [9755982059737845,
  29231421140116651, 67095223267622433, 46152206734327807, 3947178863685192])) (.w [67085671427969388,
  9766179862961362, 29231483675847826, 1772560093350514, 46151588259037183, 3948622439904708]))))))))) (.s 5 (.w
  [3787888462674408, 66844330370594552, 29250513992155135]) (.s 0 (.w [29171302052403349, 1803251734521228,
  3987449923813576, 54308109111263231, 67150748909121267]) (.s 1 (.s 5 (.w [1756291591234739, 46048470728696754,
  67079005948720182, 3863892257175364, 9771359836045311]) (.s 2 (.w [9728727806937770, 3949585713203398,
  56922060778509482, 46110150414565375, 67158651956594352, 9763567008578172, 1801247329637105]) (.w [1862797447515353,
  9738580645642239, 56909485134355182, 46111853391453002, 67181672774770382, 3900794478363800, 1784999990555491])))
  (.s 2 (.s 3 (.w [29252390553422278, 1842425490396206, 9756653868023807]) (.s 4 (.s 5 (.w [67027057363677975,
  1778185180020735, 3912339820472150, 29228239309223663]) (.s 0 (.s 1 (.s 5 (.s 3 (.w [67081548138577299,
  3947591263594210, 46151913312510315, 9755616783328613, 29230885915929929, 1771725549207551]) (.s 5 (.s 0 (.w
  [1805329373331455, 3943402613898739]) (.w [9755760514826239, 46145945975513825, 67082167132531029, 1771000503562993,
  3943813018071335])) (.w [9754729722675199, 46144092320433886, 1771403280692364, 67086221504488891, 1813379444485248,
  3967040109401418]))) (.w [3966696324295164, 9729303404908373, 67132606964364828, 46163820325896191,
  1839990880665562])) (.s 2 (.s 3 (.w [3951851594420171, 46152275453804543, 9758321521671941, 29231497866974067,
  1775727615939932]) (.s 4 (.s 5 (.s 1 (.s 0 (.s 3 (.w [9726303884517780, 46185947997405183, 67153360159807682,
  29194934031189977, 1801228790002021, 4004010612462367]) (.s 5 (.w [67106896042761088, 3959203932667903]) (.s 4 (.w
  [46175365197987839, 3978035611140912]) (.s 5 (.w [4007241417195914, 46179969402929151, 29201467491136736,
  67153772617223260, 1791925766039158, 3980576532809964]) (.w [29194938536332739, 46189865007579135, 4005317095487824,
  67153360236551910, 1799140211845125, 4007171091560415]))))) (.s 5 (.s 4 (.s 3 (.s 0 (.s 1 (.w [46161758741594111,
  3976247375904848, 9751062133449586, 67125666332340594, 29222965887198147, 1781984107324148, 3953088462198692]) (.w
  [46165950629675007, 67101958210936500, 3966489092421230, 29224499427656132])) (.w [1771949356310462,
  3961473193864815, 29228324504652740, 67110754217141959, 46160659229966335, 9749074901616263])) (.w
  [67121669303820371, 3955561800400895])) (.w [67096326126455611, 1787393589903359, 3968071168986493,
  29208309893967337])) (.s 3 (.s 4 (.s 1 (.w [1782670851703949, 3978996678069345, 29213481121718061,
  67123604701297217, 9744444770681157, 46165813190721535, 9740803906346477]) (.w [46175090320080895, 1785967926308382,
  3984012645020890, 29213412958331623, 67132538198187104, 3972467272055110, 9742199400395948])) (.s 1 (.w
  [1788919820972498, 3985387611849392, 67125254000736715, 46173715930546175, 29211832137923340, 1799493945608615,
  9736911776377230]) (.s 5 (.w [3991435562805528, 46179727552671597, 29206545779703473, 67136386725769326,
  1789277008557301, 46175640075894783, 9737481035347565]) (.w [3997619588199336, 29200077406274820, 67138104502327258,
  1790917121116182, 29211210627362544, 46179900683452415, 9732787112679557])))) (.s 4 (.w [9731607542848239,
  67090207050897830, 46169043006128127, 3978584438556598]) (.s 5 (.s 1 (.w [3978033069293567, 67117897062810899]) (.w
  [1794146353992202, 29201937615393480, 9734847112357205, 3984288069164554, 46182443304091647, 67141540530500301]))
  (.s 4 (.s 0 (.w [1795246082984273, 9732512161534702, 67144289260862217, 29201317881900852, 46183267937812479,
  3990610269273183]) (.w [9727379370934271, 3961266964560511, 46163129728909558, 1810357067810516,
  67149924432807063])) (.s 1 (.w [1805562642870983, 9720232545353727, 3993978260316221, 46158391164495395,
  67135630978911668]) (.s 0 (.w [9727911097309033, 46188147020660735, 46190350586633172, 4005110145595407,
  29195409250570188, 1798683605577530, 67154734659277621]) (.w [9725455225585663, 3979751490149615, 1823141541370785,
  67146145506971264]))))))))) (.s 0 (.s 3 (.w [46176189831708671, 1803201061770927, 54338988438962130,
  29215635174779121]) (.s 3 (.s 4 (.w [54334291231899647, 46164553771509963, 3979135842970338]) (.s 5 (.w
  [67120925851244467, 3982501405801155, 29203922186928127]) (.s 2 (.s 0 (.w [29196440574818431, 3981263262592911,
  54335047146143743]) (.w [67154940848573367, 9724956436891137, 46193526985996195, 46191170677637119,
  4010401721714933, 1802327437471519, 29194176894147067])) (.w [4000576014956947, 29202410358439935])))) (.w
  [46191101958160383, 4012395319462268, 29188897338918175, 67162432703865387, 1802449928051322]))) (.s 3 (.w
  [46157704292466687, 1809179124303970, 54340763715181817, 29222230148179763]) (.s 3 (.s 4 (.w [46179763244498943,
  67142021588723880, 1806241004060875, 46195242132919228, 3986418553279153, 9736088009474284, 29220082463647616]) (.s
  5 (.w [67119001878236036, 3982157691909636, 29210244378787839]) (.w [29195131157462648, 67153635081198432,
  4005452853310700, 46190002446532607, 9727302072432894]))) (.w [4001742696407713, 1800808687241021,
  67151298665838859, 46190277324439551, 9723710655287733, 29196371888659983]))))) (.s 1 (.s 0 (.w [1803497709641964,
  4012050936298372, 9724008267594754, 46195500004671487, 67163049534442541]) (.w [9730883807670830, 67158720250509780,
  1803283320609627, 4003323238786830, 46190552202346495])) (.s 0 (.s 3 (.w [46188490618044415, 29176650022393286,
  3996863504734915, 9728037038075463, 1799161351527850, 67154597024340363]) (.s 3 (.s 1 (.w [4011706985369694,
  29190804599728694, 9723916651206185, 1803352538714790, 67161675162585503, 46194194334613503]) (.w [4005383906872405,
  9722123479831823, 54322815079284735])) (.w [9722600109866983, 46188559337521151, 4003941690384409,
  67156727356080373, 29190799632442747]))) (.w [1802797687939195, 4006965151041285, 9724630591864831,
  67163393144265057, 46195636879620441])))) (.s 5 (.s 0 (.s 1 (.w [67161881913982658, 1810113315727785,
  9724149555527679, 46195190770479308, 4000850009861883]) (.s 3 (.w [1799144620425215, 29192344457921783]) (.s 3 (.w
  [67160782603138697, 1803644292019097, 9724043908956575, 46195225126764543, 4010814111484853, 29190615424740464]) (.w
  [67160645231085497, 9724042411273039, 46195225126764543, 1804057024672486, 4007378187674371, 29190753925535313]))))
  (.w [3991433783059726, 1806992338563531, 67159545776929574, 9730677905817599])) (.s 0 (.s 1 (.w [4003325043439522,
  46191130633452858, 67147450380533879, 9724246770351639, 1804367300657151]) (.s 2 (.s 4 (.s 3 (.w [29201203625698446,
  1820241499783167]) (.s 5 (.s 1 (.s 4 (.s 5 (.s 0 (.w [4012462604385928, 1811125901191571, 54325426419400703]) (.s 3
  (.w [67149305725226844, 4011225958012818, 46191789152927743, 9723367953732659, 29193417734209611, 1806585349093811])
  (.s 1 (.s 5 (.s 0 (.w [4012325914109569, 29185169552283872, 1808591705534707, 54324945383063551]) (.s 4 (.s 0 (.w
  [29183113203348251, 46201469833369221, 9718926875295743, 46198636560439638, 1806250538985325, 67171296174326368,
  4019541830558603]) (.w [1809059944731454, 29183934114067268, 67167241586810497, 9720694560283707, 4022221262416845,
  46200935080493304, 46197973905833983])) (.s 0 (.w [4020434484338984, 29185651093669679, 9719180099683375,
  46198661100601343, 1807754057733951, 67169371874256960]) (.w [9719888947970047, 1810703798364874, 46198501894667247,
  67154048557354158])))) (.w [4022427665848701, 1808860081585071, 67169028227869251, 9718858155819007,
  46198935943306934])) (.s 0 (.w [67137966823261660, 1811273841659999, 29184484507334731, 4015074742609212,
  54323502274052095]) (.s 5 (.s 3 (.s 4 (.w [29185857753059598, 67168615907250276, 1807682580396717,
  46198386222694399, 9722062268322334, 4014455785523945]) (.s 0 (.w [46199073417461759, 29184346960299710,
  4020503128177750, 9719244599142282, 1808439854790043, 67170677540694782]) (.w [9719614070063103, 1809878181474020,
  46198707587013857, 67160233248109471]))) (.w [54322952518238207, 4013562484506162, 67161127679086028])) (.s 3 (.s 4
  (.w [46198386222694399, 67168134864774304, 1807682587821334, 29185788812859844, 9719726284894801, 4020640527875686])
  (.s 0 (.s 4 (.s 0 (.w [4020846790544617, 1809626192223986, 67167997632320547, 29183935313195542, 54323089957191679])
  (.w [46200860123856895, 4021052784979881, 1809332579534304, 67171364727537329, 9718827558136416,
  29184415718680866])) (.w [46200860123856895, 4021052767732638, 1810019882758169, 67171364738852073,
  9718825837187704, 29184416092783964])) (.w [9717848579946628, 1813236194111383, 67164080476332498,
  46200172929089535]))) (.w [4021258564978483, 29183939292932805, 1808778595774848, 67171433717481598,
  46200860123856895]))))))) (.w [46189992733738293, 1815660964571556, 67165730236395003, 54321303250796543])) (.w
  [67158790447206543, 54318485752250367, 4019265088949738, 29185173851695831, 1813821390825550])) (.w
  [67140234890351420, 9719993430781991, 54321784287133695])) (.w [1825615310468769, 67174113637332834,
  54313950266785791]))) (.w [29178321602505169, 1824914424201215])) (.s 3 (.w [29205465214083277, 1829587348619263])
  (.s 4 (.s 5 (.s 0 (.w [1831543594328358, 54315943131611135, 4026824996906292, 29183186655491790]) (.s 1 (.s 2 (.s 3
  (.w [67159270025507269, 4011088514188712, 46194263054090239, 9723369359405115, 29195685353174492, 1803974929686673])
  (.s 4 (.s 5 (.s 0 (.w [54321097092366335, 29185859083965272, 1816427810703522, 4018991896797281]) (.s 1 (.w
  [9719339192156159, 46199470633512010, 67169440462643245, 1807823780482734, 4017479730580732]) (.s 2 (.s 3 (.s 4 (.w
  [1807402250219479, 4020228346511504, 29185642812298391, 46199060549076168, 9719888947970047]) (.s 5 (.w
  [46198873497740246, 9719201753202687, 4020571719487582, 29186266556630835]) (.s 0 (.s 1 (.s 2 (.s 3 (.w
  [9718651997388799, 54323323288809226, 4021464168502565, 1811343536810288]) (.s 4 (.s 5 (.s 0 (.w [46201478599147519,
  67172326464818123, 1809276233152434, 4023183186956007, 29183329108876730]) (.s 1 (.w [1809608204723010,
  29183590049589937, 67171639576900374, 4023389335614277, 46201684757577727, 9717735081747917]) (.w [4019471046420415,
  54321501418077047, 9717827363667967]))) (.w [4024351179692453, 29184751523961587, 9716773937298650,
  1812761038374711, 46198180064264191])) (.w [9717689924714495, 54322092465406304, 4022426657159899,
  67169921664570454, 1811408347356903]))) (.w [1814003776300290, 46196021639441219, 4019678364367991,
  54320276780027903, 9717140168900607])) (.w [54320326426148820, 9716796571516927])) (.w [4019746352563207,
  46196644255827227, 9716934010470399])))) (.s 4 (.w [9719178572569802, 46198454942171135, 4020159884502379]) (.s 5
  (.w [67169303166606577, 9718900918798096, 1808645815542564, 4019953379998113, 46198523661647871, 29183659819977164])
  (.s 0 (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.s 1 (.s 2 (.s 3 (.s 4 (.w [54321303250796543, 1810773348726251,
  4022496671832408]) (.s 5 (.s 0 (.w [54321646848180223, 4022292222915302]) (.s 1 (.w [1809727419842559,
  4022154442155246]) (.s 2 (.s 3 (.s 4 (.w [54321715567656959, 46200720928532845, 4022498317668544]) (.s 5 (.w
  [67171767212242453, 4022494570741759]) (.s 0 (.w [54321646848180223, 1809879975218008, 4023183866999519]) (.s 1 (.w
  [1809658700365823, 4023047788388737]) (.s 2 (.w [9717592799870355, 29183041020577816, 67172739118041594,
  1809470381334830, 46201822196531199, 4023595445668192]) (.s 3 (.s 4 (.w [54321646848180223, 1809673806129421,
  4023183865835970]) (.s 5 (.w [9717758644191231, 46201420960625477, 1809532897646803, 4023114630510031]) (.s 0 (.w
  [54321578128703487, 1809811253560802, 4023527462458625]) (.s 1 (.w [29183170408314633, 1809727419842559,
  4023459936855869]) (.s 2 (.s 3 (.w [1809470870114861, 46201822196531199, 4023664209444768, 29182971742615013,
  9717597366524040, 67172807805713979]) (.s 4 (.w [54321578128703487, 46201614326031654, 4023529105671521]) .x)) (.w
  [67172739056901892, 9717552485761023, 46201798053287609, 1809813730676177, 54321318360206682,
  4023526821129258])))))) (.w [46201753477054463, 4023252951130731]))))))) (.w [67173004072148498, 4022700729171967]))
  (.w [9717552485761023, 1809875571061778, 4022427549796445])))) (.w [9717599560802086, 29183170780142820,
  1809600266538198, 46201822196531199, 4023870161031340]))) (.w [46201753477054463, 4022703192915908])) (.w
  [1810895650947071, 4022360601494605])) (.w [54321550130998308, 67172807895203222, 9717621205237759,
  46201715478939236, 1809534419535614, 4023389049109099])) (.s 1 (.s 2 (.s 3 (.s 4 (.w [9717864202219473,
  67170677538908603, 46199623173275647, 4022564860183016]) (.s 5 (.w [1809745009226448, 9717600244778708,
  29183314411091025, 4023664215436065, 46201822196531199, 67172807828895367]) (.w [9717468203468068, 4022976775804514,
  1810561257773633, 46200653965426687]))) (.w [67169990254167623, 46201341160194047, 4022702939258851])) (.w
  [67170677277058008, 9716865290993663, 46198415802565784, 1811525938811655, 4022427308157109])) (.w
  [67172738796000232, 9717636191079785, 29182976262612348, 46201822196531199, 4023388628118950]))) (.w
  [4023801110839350, 9716543856471011, 46199966770659327])) (.s 5 (.s 0 (.s 1 (.s 2 (.s 3 (.s 4 (.s 5 (.s 0 (.w
  [1810071017226239, 4022910362686040]) (.s 1 (.w [1810139736702975, 4022704204784350]) (.s 2 (.s 3 (.s 4 (.s 5 (.w
  [67171148816170709, 4022769448648703]) (.s 0 (.w [1809796139319295, 4023460107985849]) (.s 1 (.w [4022840659147972,
  1809658700365823]) (.s 2 (.w [4023250839130236, 54321578128703487, 29183113063127145, 1809974520123408,
  67171984631165059]) (.s 3 (.s 4 (.s 5 (.w [67172192012544280, 1809521261412351, 4023321549514383,
  29183022555025331]) .x) (.w [1809796139319295, 29182792882340947])) (.w [46201868978669200, 54321463635963973,
  9717621205237759, 67172807984236099, 1809540131412369, 4023526929675428])))))) (.w [4024076392367381,
  29182761445700079, 1810139736702975, 67170541563188909])) (.w [4023868960276479, 67170742189983562])) (.w
  [9717277607854079, 1810700233474662, 4022977301881718])))) (.w [4023527159718800, 9717483766284287,
  67172326758481711, 46201752764085089, 1810646529804917])) (.w [67173633931498064, 4024694868281468,
  29182143020876215, 1810620773040127])) (.w [46201220977684961, 67166623280341582, 1811033089900543,
  4023803821980377])) (.w [29182139747586343, 1811651565191167, 4023528664962554])) (.w [46201853188979304,
  1809534756484187, 9717621205237759, 67172807898063248, 4023663938562045, 54321549484939513])) (.w [9717621205237759,
  4023870007859549, 1809533755132406, 46201874794493630, 67172258179618547])) (.w [4025176088578023,
  54321460878044876, 1809472084310084, 67173632479899162, 9716590413086719, 46201596612347376]))) (.w
  [9714291059077330, 67168478513993540, 46202990427635711, 4024901317162671])) (.w [67172739065355672,
  9714803706691583, 46196574937661849, 1815585917023753, 54317607907915607, 4024214015613412])) (.w [4021464246072519,
  9716911238806167, 67166622900201847, 54319791422308351])) (.w [67165867078890963, 4016379244375955,
  46200228754777160, 9715971937796095]))))) (.w [4022426916444386, 9717689924714495])))) (.w [4022083428201724,
  29184889007172083, 9714229997227614, 1823480838380032, 46193988176183295])) (.s 5 (.w [1817789218027309,
  67167860186342599, 54318098989136791, 4025107318730779, 46203094672149693, 9716452974133247]) (.w [9712535963959295,
  54317685029793650, 4028405861366875, 46201518022577759, 67178855257913229, 1820468783833726])))) (.w
  [1826369052195461, 67172601423618091, 4029505395216539, 46184326743603170, 9715147304075263])) (.w
  [46193352012912695, 1829177222107897, 54315943131611135, 9706746466828893, 29187796086878535]))) (.w
  [46195281758587375, 29203993191043279, 4030948613404513, 9710543099133951, 1819643861871592, 67182085001904647,
  54311770871732101])) (.w [29182788879001363, 1830549421293567]))))) (.s 1 (.w [9719201753202687, 4002224156000184,
  46185800796629594, 67149099722158844, 1804465036482315]) (.w [1803347027289934, 67160232209994455, 4013493349004533,
  46182295178900678, 9723531080237055])))))) (.w [1846170056951472, 67195828566227195, 4017136631505428,
  46214329141297151, 9689771346565779, 9725578846546875]))) (.s 1 (.s 5 (.w [3946148749196464, 1779236131147754,
  67112747196488422, 46145389611389902, 9742291497385983]) (.w [9723943397097471, 3962023292528246, 46134404244000716,
  1771397079645770, 67152123366583495, 1829804337852578])) (.w [67055503776834155, 3965045672424674,
  46147384620592126, 9726348578783231])))) (.w [29167921576609904, 66885904132970614, 1856695567551434,
  9729990711050239]))) (.w [1862714946044734, 3982088790509592, 9737068817154047]))))))) (.w [3870558571257505,
  30115143803348357, 9785928365113343, 1946308802654000, 56949836198254891, 29290696119351686]))) (.s 1 (.s 5 (.w
  [3835579111401067, 18344771090371048, 67068422855270350, 57064726131417198, 1741502565153801, 9845920468303871]) (.s
  3 (.w [3575955710801943, 1822052929472622, 56862206988415421, 9803726709587967]) (.s 4 (.w [57041509408771227,
  1711730714500997, 9838223886909439, 3762941355529580, 57057854004858937]) (.w [3927663001038150, 56962608581269643,
  67092131510752236, 46083918185690473, 1838483577947597, 9747101860757503])))) (.s 5 (.w [1703154469813604,
  66842060754089806, 3743770393723767, 9829496513363967]) (.s 5 (.s 3 (.w [1757176628994843, 9803383112204287]) (.s 1
  (.s 4 (.s 3 (.s 5 (.s 0 (.s 1 (.s 4 (.s 0 (.s 0 (.w [9832520170340351, 45999440039196852, 1722484244261437,
  66982661264001054, 3777512540847862]) (.w [66979431298446509, 1723714952868649, 57042320843896852, 3789262923902111,
  46001010677510438, 9829565232840703])) (.w [57046172697356595, 9809980181970943])) (.w [3733804788145109,
  1739387022743161, 9798160431972351])) (.w [3793522713698556, 45978013886631430, 9798778907262975])) (.w
  [9801596405809151])) (.s 4 (.s 0 (.s 1 (.s 0 (.w [1722618238167613, 9835956170873014, 66981080702460677,
  57035036040621813, 3812627565422324, 45992159073009663, 9814511520531057]) (.w [57068161895758265,
  45982643486836382, 9792525434879999])) (.w [1740203624659330, 66997504522236439, 3831730185275052, 3764454266549232,
  46007207047006481, 9787371474124799])) (.w [45973430464144387, 9790326411624447])) (.w [56604370461755997,
  3741432361664761, 1767079654262825, 9778506661625855]))) (.s 4 (.s 1 (.s 5 (.w [66937730951562538, 9814034631098367,
  3784398440548106]) (.s 0 (.s 0 (.w [56996278729469205, 46025556738703359, 66929953553489482, 9795954354746146,
  1740757302918341, 3813177341553788]) (.w [46015581018606685, 9794380860751871, 66966238126059091,
  56976153214727789])) (.w [57012157422938466, 9775483004649471]))) (.w [1741573969737744, 9815196916237996,
  46037720086085631, 3835854516056005, 66992900582427061])) (.s 1 (.s 0 (.s 2 (.w [46032003756442717,
  3841970809577499, 1751895384850127, 67017364922654108, 56995522487013764, 9797885554065407]) (.w
  [3835096557682687])) (.w [66986166379193559, 9773077822963711])) (.w [46042250022890434, 1760337947767754,
  67018807892377760, 3872618358935206, 3838739816652105, 9799122504646655])))) (.w [1785287585971599,
  66952837596854521, 3877704036094720, 9755004600582143])) (.s 3 (.w [3793934124766435, 46022981777970366,
  9765793558429695]) (.w [9800260050733107, 3858668353729986, 46057854892769279, 67085671991672290,
  9749071095858910])))) (.s 4 (.s 3 (.w [1815038348641855, 9788608424706047]) (.s 1 (.s 3 (.w [1757660908135903,
  57009885019760774, 3825751937039869, 45997519192195071, 9805031825808852]) (.s 1 (.s 4 (.w [3812557988084330,
  9818963095149828, 66989120666107063, 1737585945569150, 46033390759051263, 56993187664029619]) (.s 2 (.s 0 (.w
  [3877910645066897, 46049539836084223, 9791767626599202, 67044783748864100, 1775880725706861, 56934159223730757]) (.w
  [66937787261855293, 46041750310657551, 9752874296803327])) (.w [56887363013596737, 9719270472679423]))) (.s 3 (.s 4
  (.w [3904985788733937, 66975445655720416, 1793591141463556, 9804362195051216, 46028580395679743, 9745629047787592])
  (.s 2 (.w [56948862160281151, 67064093835214649, 1802393521721388, 3897839079170820, 9769213872335699,
  46053594285211647, 9751100361099470]) (.w [9718926875295743]))) (.s 5 (.s 0 (.w [9755134907152744,
  67057428138819144, 46058473368059903, 1803217327991457, 56936561033874330, 3886913004668849]) (.w
  [66978812825083595, 46028758078748020, 9742016619479039])) (.w [3936253061694464, 66984104376151217,
  1789539722559472, 56938554504900662, 9754132886692411, 46046722337538047, 9722399434003105]))))) (.w
  [9801686048616285, 67030970922665328, 3800806409931902, 46060397513408511, 9736634777053905]))) (.s 1 (.s 2 (.s 2
  (.w [67127315863367202, 46139583443291875, 56910038032607122, 1832146308618260, 9730884064247807]) (.w
  [1839968597081914, 56884957421322478, 9751637346222079])) (.w [9728135285178367])) (.w [67021006449289663,
  46120152629547020, 9732739490119679])))))))) (.w [1919953460527103, 3863066805966514, 28941078997546777,
  56897941376726664, 67008915447889766, 9711194506477662, 29176911698072054])) (.s 1 (.s 0 (.s 2 (.w
  [67011394765558727, 56961104753982026, 1858724406755327, 67287020000304712, 3786457645724818, 9705952478200002,
  46179352193290656]) (.w [2089133336206739, 9716930236063063, 67057497753043015, 9565063966883839,
  3690523192379197])) (.s 2 (.w [56924397029556223, 3578644248523435, 67250324744793381, 3877370156317184,
  9704005383572478, 66992237652036293]) (.w [56874113898771936, 3518509780839851, 66999021431705744, 9657560382570495,
  3698553065050329]))) (.s 5 (.w [3740451724466983, 66674247669383167]) (.s 0 (.s 4 (.s 4 (.s 1 (.w [9729104845234111,
  46120183458168831, 67118589258839864, 56910999613679964, 3942851573618338]) (.s 0 (.w [54314706181029887,
  3858809166107871]) (.w [9730982962572647, 29257869701186448, 67107730870099800, 46153787282292735,
  3946561487819831]))) (.s 5 (.w [66921560541546976, 3794208469024767]) (.s 0 (.s 4 (.w [54302267955740671,
  67109517498599441, 29170954327925684, 4065927073940361, 1855193878212208, 3933709744717354]) (.w [4094239680579858,
  67177893549523491, 54321165811843071, 29120108091583902, 1862827502384756, 3953088540858021])) (.s 1 (.s 2 (.s 1 (.w
  [1874841321601460, 9735969305526271, 67150474876772285, 46083616806913045, 3913165174845030]) (.w
  [67165799357166822, 1842123827465672, 46114745001527649, 9710543099133951, 3987931455516410])) (.w
  [9665738000302079, 1945743819983078, 3932131223637058])) (.s 4 (.s 5 (.w [67052539436495036, 3914536272789503]) (.s
  5 (.w [67125174751202345, 3970748804759551]) (.s 0 (.s 3 (.s 1 (.w [4058778994369437, 67184696561974724,
  9701128530821119, 1837310937147914, 46133305840797202, 3987930313032203]) (.s 5 (.s 4 (.w [9708931353581580,
  67100995954194158, 46194469212520447, 3992809320237057]) (.s 0 (.s 3 (.s 1 (.w [9706969686343679, 46183948736223418,
  67156521563469227, 1822672764934002, 4039607776600520]) (.s 4 (.s 1 (.s 0 (.w [54314362583646207, 1828296293705535,
  4004148550130249]) (.s 5 (.w [67159829506559890, 54318554471727103, 46197007981272737, 29167208232262582,
  3999140706556698]) (.s 3 (.s 0 (.s 5 (.s 4 (.w [54317867276959743, 1819019802891327, 4004698265510100]) (.s 3 (.s 4
  (.s 1 (.w [67113984178092166, 1818236582637245, 46206976157286399, 4006350137815568]) (.s 1 (.w [67174526162672751,
  1817210375579897, 46208281827344383, 4035075077742736]) (.s 5 (.w [9711352672463779, 54316498586275502,
  46206976157286399, 67179404941071148, 29175067591623851, 1815175646716366, 4035346651695349]) (.w [9710871965659863,
  54317048463955328, 46206976157286399, 67179336212412406, 29174998623934988, 1815175480710049, 4035346648061682]))))
  (.s 3 (.s 1 (.w [54322956543948572, 67097147456169479, 1812957235249151, 4008479071673160]) (.s 3 (.s 5 (.s 1 (.w
  [67163049722428899, 1814970956134984, 9711077054320480, 46202371952345087, 29178228713042698, 4037614412964793,
  54320894200162088]) (.s 1 (.w [29174648699347452, 1815588624394452, 54316085451505222, 29172730580920275,
  46207800791007231, 9709977795686309, 67180160853955671, 4037202064886411]) (.w [67180229577694399, 9710321384277039,
  54315673504196707, 1816069580645380, 46207594632577023, 29173281471999401, 4037202063772494]))) (.s 4 (.s 1 (.w
  [67175075572654019, 1819824927629217, 29171162397010817, 46209862375309311, 4038921782840792]) (.s 0 (.w
  [54316767765331967, 67110822593617567, 1821768175558590, 4013081937391862]) (.w [9710115645837045,
  54315673163236414, 67179885968387576, 1816619107375472, 29171351779949520, 4039263635664423, 46208281827344383,
  29174859016533415]))) (.s 3 (.s 0 (.w [54316355448471551, 29167168445700192, 46193307506132134, 1822475132356263,
  4013425671810589]) (.w [9708636293867981, 54314642037046909, 67182153715980014, 1817993744261165, 29172044307830096,
  4039538515783270, 46207113596239871, 9710029289913487])) (.w [67180985482171738, 4043660632297553, 9709428238938554,
  4040500129407045, 54314023463191556, 46209587497402367, 1816756851999204, 29172250376124123])))) (.w
  [67169910927282609, 4011362015510527]))) (.w [67168605225213063, 4009712748068863]))) (.w [67166337583200912,
  4008613236441087]))) (.s 3 (.s 3 (.s 3 (.s 0 (.w [54314293864169471, 29167100173931653, 46193035510490273,
  1827629296279845, 4012463642351929]) (.w [29169500242463439, 4042630869797197, 67182222380792687, 1818061795114275,
  54313404540308737, 46209862375309311, 9707505490531053])) (.w [9706411753783358, 54310870327090113,
  67186414377361011, 1822931563100003, 46213367068622847, 4012257179592299])) (.w [67119893645769844,
  46216803042459647, 4011982695009633])) (.w [67177125894195633, 4011911771324415]))) (.s 4 (.w [9712367860605034,
  67115564465469964, 46201959635484671, 4007446536023956]) (.s 1 (.w [9707296608220270, 67168615986196722,
  1821223464180244, 29167095150372043, 4042217741234444, 46205670487228415, 4009919803949333]) (.s 1 (.w
  [9713825252483047, 67175213057201456, 1819505596926501, 29177815305342020, 4042836831940200, 46206976157286399,
  4030603726142669]) (.w [9712756019860975, 67181947557233265, 1815034191585553, 29176783296316692, 9709899545840995,
  46208281827344383, 4032322835689995]))))) (.w [67173071687750111, 4010399942836223])))) (.s 3 (.s 0 (.w
  [54313469230448639, 1828432598129766, 4009646057333316]) (.s 5 (.w [67170476609251284, 9720659369049267,
  54317729838006271, 46164968033075873, 29171662129785645, 4004564662849016]) (.s 3 (.s 5 (.w [46210248585044194,
  54313331791495167, 29169239903304800, 67181604306139768, 9707225185922617, 4043592205749070]) (.s 3 (.s 0 (.s 3 (.w
  [9707437346746782, 54313407626921424, 67182497281870512, 1818611124896908, 46209724936355839, 4043180620873730,
  29169501055710222]) (.w [9706414862262119, 54311769701733243, 46204708414554111, 67186483129003930,
  1825541658719069, 4018098336293841])) (.w [54313338465351040, 29173417867077756, 67181603937690371,
  46209175180541951, 4043455489951501, 1817442545507481, 9707437709191874])) (.w [54310101976088575,
  67143468359362138, 29165188129956167, 4017894485308217]))) (.w [67187364524859231, 4015141586731007])))) (.w
  [67183378701320160, 4010743540219903]))) (.s 3 (.s 1 (.s 0 (.w [67065330376647774, 1822371803561983,
  4011502804793789]) (.s 3 (.s 5 (.w [29158412637418526, 67143202499358334, 46196936909709176, 54319104227540991,
  4006496782238579]) (.s 3 (.s 5 (.w [67180779681404705, 1819924723378317, 9706669454531985, 46206220243042303,
  4040844338875665, 29168892105759455]) (.s 0 (.s 3 (.w [67185452239522894, 4043180658835760, 9707158800101867,
  46211992679088127, 1820743729240514, 54313125851571751, 29166065538171613]) (.w [67183321956703975,
  29165378037642846, 1820950049397439, 46211030606413823, 9704685403597925, 4046960256338002])) (.w [9705955326359606,
  1823421060139551, 29167645334357825, 4046891405924636, 9712642467694437, 46214672738680831, 67185383517191810])))
  (.w [67161597160744487, 4017340609986559]))) (.w [67159535258813375, 4011774332370943]))) (.s 3 (.s 0 (.w
  [67128002985097728, 1828945106115716, 4039608010435256, 54307696794402815, 29179959832135857]) (.s 3 (.s 5 (.w
  [67157346777994496, 54315393375797247, 29185815801742140]) (.s 4 (.s 0 (.s 3 (.s 5 (.w [67169853793053252,
  46208145405530268, 54314981058936831, 4043866425916275, 29169049382738931]) (.s 4 (.s 1 (.s 0 (.w
  [67170402435215613, 46206563840425983, 1829925821502555, 54312624765182556, 4048198282207381, 29188426811860468])
  (.w [1820945158768527, 1818939079727817, 29166684246947736, 9705443550322250, 67183596820419965, 54311688082608436,
  4046547879919839, 46211236764844031])) (.w [67142639973816582, 54312232279867391, 29189856625176535])) (.w
  [67188682066774956, 9702076176690718, 46213160910192639, 29165791335100028, 54309077097810108, 4049640251451367,
  1821979470804279]))) (.s 4 (.s 5 (.w [67168548138981657, 46207046021993657, 54313400510971903, 4047508573867371,
  29169049399863186]) (.s 1 (.s 0 (.w [54311476365623295, 67186276684221165, 29160857017024615, 46202071501603455,
  1827640250682509, 4051359425952093]) (.w [9704284191990392, 54311414104507152, 67186551826146426, 1820882725611155,
  46213446722909571, 4048540989616073, 46212198837518335, 29166066938950464])) (.w [67139685030072942,
  54310583012425727, 29187451408977266]))) (.s 2 (.s 0 (.w [67188132356578512, 1822872577551065, 54310537991092772,
  4050396022904516, 46213540659665373, 9702159322972159]) (.w [54309025907492966, 4050739615978892, 1822872484412962,
  67188132356166295, 46213540843062974, 9702777798262783])) (.w [29180832442744831])))) (.w [67187513820114302,
  1820326685091822, 4045929266587809, 54311408864065989, 9712798255320426, 46214535299727359, 29176784633338244])) (.w
  [67170061812065710, 1823402595713023, 54309898142973053, 4058230961451331, 29181855379561309]))) (.w
  [67189099870454712, 46214448989492352, 54308246550216703, 4052668532886948, 9701702533205851, 29161558618492975])))
  (.w [67169636588416750, 4017409329463295]))) (.w [67166406880098037, 4015416464637951])))) (.w [4012049210277887]))
  (.s 1 (.w [9707450722680831, 67151367612555533, 46183949071268592, 1831809776474919, 4040088713634189]) (.w
  [9702296761925631, 46212054719997163, 67172258227093346, 1831177264382317, 4052732423884479])))) (.s 3 (.s 4 (.w
  [9708449868733053, 67110135620051334, 46185673119498239, 4010057848429707]) (.s 0 (.s 3 (.s 1 (.w [9707038405820415,
  67120581107555556, 1836896398762696, 46193982675093427, 4020228721320014]) (.s 2 (.s 2 (.s 1 (.w [46209361658028768,
  67184765059164757, 54311564267680468, 9709855904366591, 1821223249682278, 4049640229747240]) (.w [46209153289838463,
  54308955767996230, 9703671151460351, 67191155961763211, 1820672435655045, 4056031072202606])) (.w
  [4035826149228543])) (.w [4036994380333055]))) (.w [67207910847771730, 4026686458822655])) (.s 1 (.w
  [46190552202346495, 67157552225501338, 9688961394263166, 1831946293571772, 29175406366032604, 4020778385785209]) (.w
  [9700569790865487, 54312026676992116, 67201738786183853, 1837298375840368, 29161320727941287, 46208969022111743,
  4055412558549115])))) (.w [67200558409258897, 4024556155043839])))) (.w [4024487435567103])) (.s 1 (.w
  [9677901347684351, 67164836752263195, 46140798603192035, 1851530335766640, 4065444786184966, 3998650426088589]) (.w
  [4076096695391746, 1847672585753598, 67208954411986454, 9702777798262783, 46223535810350932, 4020021273640709])))))
  (.s 2 (.s 2 (.s 5 (.w [29180969881698303, 66987281617314822]) (.s 2 (.w [4071768106749062, 9688621586055167,
  54285242971206857, 1849840958073278, 67249843284377622]) (.w [54289997874782519, 9685941526462463, 4062559379288183,
  1842191991129988, 67247162830383044]))) (.w [9665188244488191, 1936526287368517, 67124497789638955,
  3975354873281063])) (.w [9654536725594111, 3981335881886481]))))))) (.w [29097338278510591, 4100492857796922,
  1931820068652001, 66956895772198123])) (.s 1 (.s 2 (.s 2 (.w [46102773689495649, 9712398525005823,
  67264822984470931, 3959482773829810, 56893899153293471, 67249846928513656]) (.w [46093273015781410,
  9703327554076671, 3960169794160932, 56901731756523182, 67248540777353155])) (.w [1972750605674785, 9690270853496831,
  3946564547346377, 56914506522930584, 31364531706654867, 46194404132506120, 67268742516054899])) (.s 2 (.s 2 (.s 4
  (.s 1 (.w [3959687839146207, 56893819508726558, 67273484120195029, 9708481514831871, 46097762936705526]) (.w
  [3962710746716568, 29188254431193973, 9714116511924223, 46188755818895535, 67263243743146627])) (.w
  [66960258131558399])) (.s 1 (.w [9702021884018687, 3961474919505399, 56892788863105557, 67314165548913418]) (.w
  [9708962551169023, 3957488888199379, 67502455212804115, 46174851757215959, 67352441798241806]))) (.w
  [67221873397380934, 3971505782074577, 9679413176172543]))))))))) (.s 2 (.s 5 (.w [1587392631596649,
  9943295966838783, 66542519458748406]) (.s 5 (.w [1655992463192348, 67031178410774812, 9875538562777087,
  66668066522561459]) (.s 1 (.w [1743481844269055, 9885879888197988, 66689510080258357]) (.w [9831145780805631,
  67205589363043398, 1795686121347917, 45984222171903307, 66831203647862969])))) (.s 5 (.w [1684134412946581,
  57186569580837148, 29377751120753002, 9977312107823103, 66522524141160653]) (.s 1 (.w [1778963857890321,
  57011401159923700, 9813278716854271, 37478365674210465, 56870042724919430, 66646830021484478]) (.s 1 (.s 1 (.w
  [9874763630988157, 1682901698038887, 67047876253418205, 56925920529739026, 9830939622375423, 67259188279802370]) (.w
  [9854166805512191, 1709479232558803, 56971678830205328, 56947833437656992, 67303581218257132])) (.w
  [67248674491026198, 56933333669883065, 45910955815365273, 9824548711038975])))))) (.s 0 (.s 5 (.s 4 (.s 3 (.s 0 (.s
  1 (.w [56874110474200099, 1947509970698239]) (.s 1 (.w [45870357201784967, 56812475849426542, 1815637294841855,
  46062273447543407, 3906359792402239, 1963611646050889]) (.s 4 (.s 3 (.w [3943398878200578, 54381573230517097,
  45990509805567999, 29416495031177847, 1928719980841770]) (.s 0 (.w [54311000708843483, 1943756586118642,
  29519139455350751, 3998719813431807, 9712742122389503, 46199941290674849, 46085542472674034]) (.s 0 (.w
  [1912956738231509, 56796373024503674, 46187666267260474, 2011833287689228, 3961060642718799, 9717395031474768,
  46130972416016383]) (.w [1906420595223526, 1895293763352418, 46127124125319167, 3976866069891251, 9711743403692012,
  9702664434537874, 56867842024341864, 46112358364406249])))) (.s 4 (.s 5 (.s 0 (.w [54306152989808521,
  4046067334365188, 29253898354577945, 29072471515946823, 46146090700898303, 1917044268335144]) (.s 1 (.s 1 (.w
  [1839380976552488, 46059160562827263, 9673495521914950, 66956891012675233, 4068057239343920]) (.w [1821506442527922,
  4093000787463650, 46069262325907455, 9655976970758698, 66974826807882710, 4007790002440680])) (.w
  [46163107823707001, 29214439984453350, 4030122665136423, 4088466273268533, 46120082944830269, 9719820228493311,
  1834079049591496]))) (.w [9574753413103615, 46150415235763970, 4180206731963783, 2009659776117326])) (.s 1 (.s 2 (.w
  [1915005658202111]) (.w [9647870936350719, 1944024664659212, 46127728731447893, 4035827358837720,
  2001463801827685])) (.s 0 (.w [46162308497407999, 9685474037415249, 4035620764714156, 1826428671847686,
  29159626201873408, 1966371728604417]) (.s 0 (.w [46103557298995597, 9658172096239876, 46157429414559743,
  4133477508552644, 29110401304283470, 1883262449708051, 29170524571667012, 1918255139776069]) (.w [9636944539549695,
  29088684887215584, 4054656261570541, 46161494180672407, 46119079610715397, 1887195000272549,
  1946619921319563])))))))) (.s 1 (.w [56898437258424282, 1921396569538559]) (.s 1 (.s 0 (.w [9684340918138432,
  56869711071789864, 46014630341902335, 45903992906139184, 1831899915822126, 1941122161643190]) (.w [9668752386090508,
  56881660971557981, 46007689674751999, 1740605744813676, 66804883515621647, 1930068441543881])) (.s 4 (.w
  [46043904838991871, 9717413013711111, 1860248209700436, 56876776660935165, 56837879458515740, 3992876992870496,
  46017461397212238]) (.s 2 (.w [46158713199783261, 67238849108720748, 1878240738148351]) (.s 1 (.w
  [46111573392929721, 3990746759673042, 56893955249216934, 1879016742686417, 46047079588414675, 9662095868035071,
  56788884502990496]) (.w [1775919430342954, 67117488365906843, 46166338466919505, 9662576904372223]))))))) (.s 0 (.s
  1 (.w [56831023630554124, 1961597463429119]) (.s 1 (.w [3969856634282449, 46042171512382520, 66884598382387770,
  1847523132047359, 56760865132602285]) (.s 5 (.s 1 (.s 5 (.s 4 (.w [56898834687353208, 46118190593343487,
  2048258964383921, 67052273995142573, 1858458235199917, 9706252124765102, 3978859461713376]) (.s 2 (.w
  [3895915286130059, 1934823730977025, 46142448568631295, 54287001594738063, 67077289817474433]) (.s 2 (.s 2 (.w
  [56862213669705564, 1859612595325171, 67240634417149238, 46125818455261183, 9701464407116145, 4008547135340502]) (.w
  [56864551380019758, 9707656881111039, 1882632523581594, 46124921964182035, 67239878450210776, 4036653363054844]))
  (.w [1976670647654312, 9614748148563967, 4037752936508395])))) (.s 2 (.w [1949859383544553, 67176724857654320,
  4153337096196708, 46189865007579135]) (.w [46071784994650434, 9662321622766558, 4115060732981084, 1897550911111167,
  56812887353709764]))) (.s 4 (.s 0 (.w [54282201868533759, 46161246761251461, 2123236040720277, 4056925592819671])
  (.w [54176513240491031, 4043180586387011, 1902439599888199, 56863099644564636, 31466992236287363, 9725295396455813,
  46162514655838207])) (.s 5 (.s 0 (.s 2 (.w [67135562105307429, 1913708951079188, 54266946144698367]) (.w
  [67108623493912842, 1853226848616447, 1915304662670772, 46252692630976355, 4080772873768461])) (.s 3 (.s 4 (.s 1 (.s
  0 (.w [9692458267573508, 67480808177687300, 46164988557000703, 67238022575306680, 1840669748212866,
  56780361250261960, 4062353484088614]) (.w [4044004776921246, 46146915334619135, 56807024509574740, 1863689609323532,
  9665592385086339, 67189987788219558, 4078364056729536])) (.s 3 (.s 0 (.w [67194591726248853, 54300966293354572,
  9688065452113934, 4076303310915900, 1858051776013395, 46219414382575615]) (.w [46258625126911635, 67109173542777191,
  1783821176983617, 29103248984346918, 4077883904157062, 9695424814252031, 1857570335231581, 46175055216806662])) (.w
  [9556948825599774, 1942709908611100, 4112175526058706, 46256454180536319, 67345843989342281]))) (.s 2 (.w
  [46197286711066623, 67115703742556019]) (.s 3 (.s 2 (.s 3 (.s 2 (.s 0 (.w [9676733116579839, 46239601165893290,
  4114030338548914, 46223542710500856, 1862733382747739, 54280693367197608, 67243382715796123]) (.w [9675771043905535,
  4063727670723794, 46224284651503467, 67225172079037470, 1884720804566931])) (.w [46210025013840780,
  4081869102074473, 1940794326059566, 9654605445070847])) (.s 5 (.w [1886095642075446, 9664157452337151,
  4100011746834668, 46238440772977534, 67255889821595917]) (.w [9638318929084415, 4092315065015928, 46207517650346391,
  54300277308255330, 67299114279353638, 1915438793983312]))) (.w [4087572774283439, 9629110519201791])) (.w
  [67279117240196434, 4193195437959116, 1931517633625246, 46230985901249650, 9619489792458751, 46186329726929704]))))
  (.w [4116227790041736, 67278154430939135]))) (.s 3 (.s 3 (.s 0 (.w [4259373517119954, 28994334520452802,
  46175157190861929, 1964689839882239]) (.w [56764418175659780, 9596496931289111, 9613067829289711, 4139937469239875,
  1928218260648535, 67294922258313801, 46185604400021503])) (.s 0 (.w [1897096415863495, 46216710291884256,
  67237816310190755, 4142755533653460, 9580044812812287, 9671238773161293, 46336067770254222]) (.s 0 (.w
  [4236281029666411, 67249979670298350, 56699959922735620, 67326739189445781, 4142754861618138, 1922239439620299,
  9591103261590854, 46225736574435327]) (.w [4180687338607764, 46178268571113405, 56738168630492655, 4216352956297373,
  67272932138391088, 1935089180188191, 9611243455250431, 46216035387629793])))) (.w [9568643250926212,
  31082163763612754, 46258240886931455, 67496132991347435, 56702437476002024, 4191065221263306]))))) (.s 0 (.w
  [2118761873370253, 56669037443387110, 31337662109169344, 9559814254549013, 4185017355485467, 2009233680134763,
  46213435788099583]) (.w [4288439653448086, 56671304706942009, 2032940218945515, 9590126966156720, 56719273887019858,
  46269304722685951, 46199018153686639]))))) (.s 1 (.w [1964346242498559, 56823280624834517]) (.s 1 (.s 0 (.w
  [46030573260505087, 66883775098959917, 1927009397936891, 9527408487692365, 56781903417130826]) (.w
  [9609566750940643, 66871473696135302, 1915844802188507, 46165263434907647, 56795014309585967])) (.s 5 (.s 2 (.w
  [46105340051193855, 56871689879568705, 67197548311217982]) (.s 1 (.s 4 (.w [67014616197613525, 3910345089608167,
  46102041516310527, 56825729025985809]) (.s 2 (.w [56758651595185572, 1952256906877275, 56880969436563469,
  9701678286635007, 46135706633883116, 67246063134515703]) (.w [2012192226463997, 9668211901464575,
  56760056083100192]))) (.s 4 (.w [67022380860861622, 9676290757509888, 3903129944760336, 46124787663110143,
  56824274725279239]) (.s 2 (.w [9693624144735343, 4176494997952379, 9600273431378862, 56783529099655151,
  46124100468342783, 67340552414272051]) (.w [56720170471305483, 31017291850030069, 9600523216879615]))))) (.w
  [9482373279091433, 56659696579441140, 2024139082321714, 4357639713479914, 31357178459423375,
  46178663732871167])))))) (.s 5 (.s 2 (.w [67151369330472635, 4140005446261669, 1946479178547199]) (.s 2 (.s 0 (.s 1
  (.w [2003928661098495]) (.s 0 (.w [4121593116868396, 9627636096565295, 67319524571569249, 46297019839647450,
  1929075908280680, 2030110781734911]) (.s 5 (.w [67488780373732725, 46265874216441536, 31324949043690636,
  56658590186213100, 4105852937934960, 9636051186352127, 1996823528681714]) (.s 0 (.s 3 (.w [2013618107318271]) (.s 3
  (.s 1 (.w [2045916261384191]) (.w [56708137624465264, 9564239333163007, 4249270012582090, 46272848908711811,
  67443975018490734, 1976251718689027, 2040087188430082])) (.w [4302872282049228, 2040264466753317, 56683270797268784,
  46277876909163208, 9540187516305407, 67551040932817279]))) (.s 1 (.w [56724236411464208, 2029561025921023]) (.w
  [56661069065033037, 46272467023469729, 31407962876728898, 9567744026476543, 1991921664229719])))))) (.w
  [67440058283730560, 31379718352116152, 56708900574872180, 9635226552631295, 1995571154763906])) (.s 0 (.s 1 (.w
  [56749872719941937, 2044541871849471]) (.s 3 (.w [9622513449435135, 4106607752237736, 2039346846789195]) (.s 3 (.w
  [9542661417467903, 56670826495454420, 2033151936990765, 31484515479270818, 4284522629959717]) (.s 0 (.w
  [2047046498653889, 9539294163107839, 67402949246676724, 4126812924453171]) (.w [4214154122249335, 56661481783227602,
  9550976474152959, 46304015952633518, 2048959819105479, 67493933824558216]))))) (.w [9587741394206719,
  4280330467759926, 56639700324913430, 67508777407042800, 1904314168571324])))) (.s 0 (.s 2 (.w [67426108348713778,
  2033340597141503]) (.s 2 (.s 0 (.w [4278064765407119, 46340727647296613, 67416212093441892, 2099998489575423]) (.s 3
  (.w [2062065338417151]) (.s 3 (.w [46271752976518052, 4251262116583100, 9554687325896703, 56683127764799771,
  2025609086135468]) (.s 4 (.w [67552414317162351, 9547539711636519, 56693995902254393, 46329296825876479,
  2024308199088806, 4266861975484931, 2069632378889301]) (.w [67393329847376335, 2126455488118783]))))) (.s 0 (.w
  [4273529612380878, 46344563172216625, 67525063574488225, 2145215905267711]) (.s 5 (.s 0 (.s 3 (.w [9555718118047743,
  2086434150195544]) (.s 4 (.s 3 (.w [56681345855401607, 9541287027933183, 4265555963133721, 46278839601773891,
  2110610962377645]) (.w [4250231887147064, 31512828143199420, 46284255890569291, 9548227695083519, 2033650831395741,
  56621701312893101])) (.w [9468925418930175, 4329395958470460, 2167230926891501]))) (.s 3 (.w [9555374520664063,
  2080036428713306]) (.w [9553793972699135, 4281086050514117, 46290838017644814, 2033223092571727, 31427066323315418,
  56652555325349664]))) (.w [30986781208387499, 9562104722916129, 56582359885642499, 2028530233769983,
  2149971464367135]))))) (.s 2 (.w [67370789634287177, 2011968839876607]) (.s 2 (.w [9608975712518143,
  4191957074314727, 56702171301622985, 46295181950686655, 31330517544407482, 2070651515963184]) (.w [2029514892850870,
  30922115491140740, 31000044212719062, 9552763180548095, 56595794981697766, 46241617486382408])))))) (.s 4 (.s 3 (.w
  [9542488302723448, 30232379961681227, 4296204409583829, 46135233023574015, 56697218784709781, 2126823072735655]) (.w
  [2136428396776093, 9584932819396134, 56603006384904566, 46209656216879103])) (.s 0 (.s 2 (.w [46306082017067707,
  2130441217769471]) (.w [9495010695576893, 56542004783599053, 46220101577342975, 30410979844052822,
  2215707720734076])) (.s 3 (.w [29999145327025674, 9505896497414143, 2133726887109435]) (.s 1 (.w [56602048372433919,
  2160952665440255]) (.w [37038840914285359, 9235077263679883, 56565418205962647, 67519978536068331,
  46276176029947835, 9344474446561279, 2191136808858418])))))) (.s 5 (.s 2 (.w [37411215773645579, 31181807651175477,
  9779632140884650, 45982194748882943, 1710200137194871, 67280766721687683, 1914191718546655]) (.s 5 (.s 3 (.s 4 (.s 1
  (.w [37371752243060382, 65322678344057021, 56929080030204107, 9830321147084799, 1884120644523155]) (.w
  [1916666419850835, 37383062530781989, 57065137650111725, 46008148707042152, 9723462360760319])) (.w
  [1919079884686751, 9645122157281279])) (.s 2 (.w [2017207750445375, 56901868558892847, 31363227417767824,
  9621001620946943, 37413338517287667, 1878036590745373]) (.w [9512974603517951, 2063235860890861,
  56768825552310402]))) (.s 3 (.s 1 (.w [9780067181805221, 37308147517358079, 56787718388820755, 2008368028220542])
  (.w [45998687423299583, 37309486070297993, 2017965563767434, 56712744510734553, 9552810899871528, 2138073329629122,
  9630063233801060])) (.s 2 (.w [56818365675330088, 9477309195091967, 31181738277008193, 37394973852824716,
  46069150924354991, 2024974235441344, 37219523476196102]) (.w [46093135040245556, 9473864172208224,
  56763461682837940, 9537968062166412, 2152100125904991, 31198024392264779, 37256333031899135]))))) (.s 2 (.w
  [30647104300297974, 37320297232145249, 67231494995512559, 36955638726230547, 46149114357874687, 2074204284969534])
  (.s 4 (.w [46144256729715836, 30536329102373440, 30651086095285940, 56550776836676671, 2079204724869349,
  9520877343342591, 37152274412008967, 37170681654532296]) (.s 2 (.w [9663892881245380, 37207610922893311,
  30878823152334168, 2158437618293614]) (.w [9480813888405503, 46285668672291221, 37062014932066346,
  37165101654265291, 30487741888532818, 56540878959029371, 2203987193348500]))))))) (.s 5 (.w [9616947171819519,
  29347137078143214, 66628343148452329, 2441060155759147, 2016658784375538, 2907665676791893, 67022038985852851]) (.w
  [67141471951426494, 31187853798506673, 9511325336076287, 2251140445782727])))) (.s 3 (.s 4 (.s 5 (.s 0 (.s 5 (.w
  [36105281796571135, 4164125619604283, 10149944185836241, 18324582428328492, 29352111777201893]) (.s 2 (.w
  [9781599038078975, 1681921850010776, 4312216189883689, 1623820930021712, 45313091870284042, 4435705069005093,
  45411014752264168, 29307084218425445]) (.w [45385847129767935, 45109602704602256, 9747513195429626,
  1711769364605910, 1528974056435664, 40499205813002392, 29443485000609628, 29198029209388118]))) (.s 5 (.w
  [29640499138926113, 29140023510976806, 1587781135056779, 45042868221378559, 9896275130162844]) (.s 1 (.s 0 (.w
  [29560028363392701, 1613151343033215, 45403920352149503, 9922899739236020, 1431707204409110, 56598323289990494,
  9791190803921844]) (.w [45447497349868462, 65183654216895089, 45340831269859980, 1508261556611601,
  65088275109761665, 1624420149144030, 9871965149986815])) (.s 1 (.w [29566486989581312, 9835543827316735,
  45373880439749225, 1602375816839116, 4376812445908021, 45434393485068212, 9792068844859390]) (.w [40433509718683255,
  9778163064242175]))))) (.s 4 (.s 3 (.s 5 (.s 5 (.w [30012408777782690, 40273599953151048, 1595457958912968,
  30248253857599154, 9845164554059775, 65029195458878553, 40436258421239527]) (.w [9625342620020116,
  64987570063385478, 30356627595324158, 1749322999791615, 45624579273719704, 40149974946388692, 9827972229720847]))
  (.w [1816668086992895, 56228856683290586, 39987659744669624, 65309745565082206, 30158049429165439])) (.s 0 (.w
  [29611511963602478, 65345421466378809, 1675251280564566, 45715013423333375, 29232101066082307, 39938660671647051,
  9727730939824901, 1918880542905851]) (.s 2 (.w [9828259562782719, 45468534143429643, 56181334188199976,
  65172403960250340, 1997212448621867, 29489120533731171, 1721842002270859, 30039485163823559]) (.w
  [56236175519814539, 30019762634282768, 29400412437250790, 1723585557966926, 45510042687924183, 40075756508873501,
  9719201753202687, 65290267428664037])))) (.s 5 (.s 3 (.w [9616222415669193, 65008767791387505, 1732378792137980,
  40063182805513572, 9656804468326399, 56267924473297603, 1771030006922716]) (.w [29260690053539346,
  65323235550482791, 9589576461733619, 9620314426179583, 29301436616130743, 40160419361516641, 1841944677356054])) (.s
  3 (.s 1 (.w [56195841635305995, 65388108851073840, 39702128985255876, 40296346287301031, 36748543101277329,
  1949777713430527]) (.w [65268821227012113, 9610933254295766, 39703640137341589, 2016023289004031, 39904511588667251,
  30343363116559841, 30788594951724562])) (.s 0 (.w [29928369527423278, 9408383559925759, 45845576101966010,
  39970548619699253, 65469123932291311, 1950826606438373, 2081558660383710]) (.w [39790777238707028,
  30048489314728868, 9559016652931071, 39922718173319435, 1984252082882893, 9400169796162809, 65378836972481628]))))))
  (.s 5 (.s 5 (.s 4 (.s 4 (.w [18319671865105219, 67458749608773046, 47460282980878922, 29180914534149182,
  29300001916017918, 1866563650698001, 36037661831462911]) (.s 1 (.w [2372273732044914, 36034432016056319]) (.w
  [2276335670002492, 36065080902680575, 29229577221967396, 2195384224621619, 67401644121398985, 36042544077010345])))
  (.w [45043856948814179, 2697863140123707, 29228194535338226, 29135139673045169, 67454008417359255,
  45102997763522559])) (.s 4 (.s 5 (.s 4 (.s 0 (.w [67471324966148952, 45043280538238975, 1750591828114479,
  18398138626242960, 4494941133296622, 67394566407614851, 29108788578337197]) (.w [9673610860918543,
  45090490818756607])) (.w [1887052630058020, 2069077577748103, 29047692298750681, 45046441634168831,
  67404668410056725, 45129881064824904])) (.s 0 (.s 4 (.w [67358213837911999, 31383498513064891, 1644673973205591,
  9747240845594090, 40164885941836937, 45142305304215551, 28933820952962977, 29107815074200835, 1903168228546480]) (.w
  [40380045712235938, 28895267315328728, 31506918483042105, 31344122510454086, 28974692564868710, 1809266717399266,
  1901067441301233, 45202709724266495])) (.w [31083606296729962, 1824858597482523, 9614390990340799,
  45158179503341567]))) (.s 3 (.w [29024506377655378, 29248386253508583, 2075678683313258, 31182081913292723,
  45156667674853375]) (.w [29072199631635112, 28952555927952849, 2636698562690852, 9583828415574892,
  31317253039994911, 2261428490303564, 45232190379786239])))) (.s 3 (.s 5 (.s 4 (.s 0 (.w [9426195101062056,
  40086270927091130, 31232590298710818, 45220576788217855, 9671661744878311, 1976405434816242]) (.w
  [39764458770907195, 31291964142959924, 1875955074940234, 9500721174727453, 36308750750914303, 9416285636599399,
  45112137453928447])) (.w [2041530972999082, 2307394350310358, 30870026660401987, 39704739696639172,
  45229304161763327])) (.s 4 (.s 1 (.w [55797475476268673, 39838400510602952, 45141824267878399, 2088643825208767])
  (.w [9374494000155460, 30657545799231062, 36066042975354879, 39592111691614589, 39786998559173311,
  31136726750132852, 2109328274145160])) (.w [2089306519408505, 64985406024037157, 36350893890183009,
  39371728154651153, 45319532834717695, 30783579231997729]))) (.s 4 (.s 5 (.w [9493870588985343, 28883827174068637,
  40061256597352042, 45269081136820007, 9758510625798741, 2068825871142872]) (.w [45169055671601003,
  39447112979289099, 2023532619668973, 9384056865161215, 65234234611878280, 2192163285943445])) (.s 0 (.w
  [9378989920013914, 39608463485232258, 2151344533058510, 45341248189366271, 55441917296679412, 2266307684895938]) (.w
  [2357156092679513, 30694998644697775, 65106487171497757, 9465927694034215, 9230422115200506,
  45337606057099263])))))) (.s 4 (.s 5 (.s 4 (.s 2 (.w [9872927222661119, 56846484800718472, 29213641542532151]) (.w
  [9577732484785704, 65348870468455409, 4184468381841593, 56921033861952576, 29130186188390399])) (.s 0 (.w
  [9719329184115118, 3598496165224856, 67105600621842890, 56739139528241377, 18597379101607909, 29053151654969343])
  (.w [67106768153560834, 29009535985454555, 56924950514577205, 57247309990760647, 66229084584839891,
  9662920501755903]))) (.s 4 (.s 0 (.s 2 (.s 0 (.s 0 (.w [2291278925655305, 29489176734859263, 29586556110107712,
  56522955763617881, 4367055924405377, 56493782351724822]) (.w [29490131949891366, 4289675906350106, 1971287546913373,
  2313923288709445, 29919576475978108, 56596880003432447])) (.s 5 (.w [9624781192167423, 29665663120075205,
  2098699714127673, 29285767442059237, 56519103282101399, 65314152658364949, 56682793470047336]) (.w
  [65547939275996933, 9555099642757119, 2229818810748137, 29993929627113224, 29587862357304796, 46269446501520506,
  56524072749161851]))) (.w [56208342774063000, 65493923850811655, 29593361293578508, 56437133271668641,
  9397256544497297, 29115026610586626, 45915605575925759])) (.s 5 (.s 1 (.w [45739980105698698, 56583964337957079,
  29043050196215888, 1827121818259234, 9588566027927551, 65435518187050078, 56707734722326836]) (.w
  [45938806022440430, 9664844647104511, 65442591348315800, 56553385991863772, 56631591189399730, 30287078805151068,
  9547280550327711])) (.s 3 (.s 1 (.w [2016692205450465, 56615135054974199, 65449941471854591]) (.w
  [45995250297897911, 30259385286345519, 2310770466523391, 37157047877089733, 9505896497414143, 56688140860393934,
  65498050269516318])) (.w [9491602846253055, 46254561227864399, 65695068650056697, 46033648431751561,
  2199370623736559, 37134742841876079, 56528654919274050])))) (.s 0 (.s 5 (.s 2 (.w [56490992648284213,
  56595783075844746, 4406087057030091, 9581762799730687, 9502051238166975, 29114726221052506, 2109772887430267]) (.w
  [9444598724165631, 2190030257367830, 40327200391844153, 29311611009062833, 45822894858684141, 56542195461388719,
  28853087010183857])) (.s 3 (.w [56373278696139285, 28997490491100570, 29060720576409951, 46038319899774770,
  2158990260814443, 56412437257823229, 9359317853536255, 46067669050226393]) (.s 2 (.w [46332063872797769,
  4416807037522575, 2261085759617296, 9451127074455551, 2427177214664780, 46170091735750054, 56402287277504014]) (.w
  [2503455076924560, 46210862376970603, 28669231854268139, 9312245011972095, 56314409352619525])))) (.s 3 (.s 5 (.w
  [56560258085418819, 29031444129145917, 65545191412313495, 56768129028496574, 2111688792072107, 9530085753225215])
  (.w [56534485523426096, 65673214463328803, 2132722175339000, 65469597718199907, 46183976668108954,
  9443980248875007])) (.s 1 (.w [2082569623221012, 9390482042896202, 9566644514848767, 28737459233904180,
  66447199712130650, 66094953342207741, 56538082305428668]) (.w [46167813059481637, 56505967829650602,
  37058560444248436, 9444873602072575, 2298806260332350, 65818141994555201, 56487210254584875])))))) (.s 5 (.s 4 (.w
  [9567324920001280, 66922533536857775, 36096953254185973, 67213009150833523, 2064625165355030, 2506070669487838,
  28941070188412927]) (.w [2565300258902654, 9431934168458455, 28857257357940085, 45205114905952255,
  67152672830597508, 67325571536992847, 2840320792096758])) (.s 0 (.s 0 (.w [9300562700926975, 28501624834161826,
  28772617701406066, 3125774659238866, 2386653918414448]) (.w [28679192688601928, 67015165063113501, 9596058166624413,
  2403814688518494, 56323789442503752, 9316230741622783])) (.s 0 (.w [2226583841668242, 66786191848766538,
  2394395463165826, 28539551291623388, 36964962583110099, 9324820676214783]) (.w [36864083115528113, 2393021303360255,
  66859171828653526, 9236250054949194, 9334510122434559]))))))) (.s 2 (.s 3 (.s 4 (.s 5 (.w [67161881103417300,
  1534302706348264, 36305668898166559, 1676049025010027, 9973601256079359, 29488086362369088]) (.w [1902307643756054,
  9821731212492799, 45897538020834568, 29746051237625894, 1755478286508921, 30322611796647741])) (.s 5 (.s 5 (.s 1 (.w
  [29411180128763903, 2895569218996254, 55385027385907649, 55126668387821696, 18373678157053142, 66992694209664579,
  67402953587113476]) (.w [38151340171990565, 31436345590274965, 38641520734058155, 47602058964937026,
  29349126441271295])) (.w [1920660321400883, 18421429655231405, 2534379857220857, 29147915813388287,
  66732384648345307, 31365153308816254])) (.w [2282327164856157, 29038248448431179, 9446797747421183,
  1691557305573549, 30911397754438407]))) (.s 4 (.s 5 (.s 3 (.s 4 (.s 0 (.s 0 (.s 4 (.s 0 (.w [1802375390239510,
  46289109565114335, 9699085550523065, 54301099724636159, 46151409907653103, 29180765012671769, 29357117787698775])
  (.s 2 (.w [54372610036203881, 29240418140591267, 3953500308667980, 9739981855513569, 46165675751768063,
  29352714751003897]) (.w [29345767594703800, 29266882855681049, 3946147340908030, 54349304609067803,
  9704239613381075, 46130834977062911]))) (.s 0 (.w [54287561987719167, 29227796845144168, 1845264757006482,
  46295509970127655, 29097545436612337, 67147450054650453]) (.s 4 (.s 2 (.w [46148564602060799, 1788360335036754,
  29179751865170796, 54373198206924767, 9757278813081780, 29241036991161177]) (.w [46153731393639178,
  46200104209612799, 54323134488353244, 9699307984244914, 1867799838386522, 29255218225174423])) (.w
  [9751495124815440, 46295555562799103, 29191584081164664, 46183157353273316, 1847398767797622, 54272227898621298,
  29294640847116097])))) (.s 1 (.s 2 (.w [9783827713348934, 67240702609847751, 46123000956715007, 29243440788356785,
  46193513215799652, 29351404368344192]) (.w [67272107329105140, 46164764160964644, 3861553718720955,
  46123756870959103, 9745304554956694, 29300153665389804])) (.w [54323708432482303, 29330135273304189]))) (.s 1 (.w
  [46064719443317642, 29507810377590629, 66931397055560542, 37524356948230178, 37679578153317091, 9825510783713279])
  (.w [66862953012781666, 37624737759984765, 29358747168014335]))) (.s 0 (.w [46247864245944319, 1827707757204444,
  9676562348672393, 67057222625744730, 29074135611287590, 29199769194531609]) (.w [37522287770830913,
  66901160025041035, 29280686950373187, 9725523945062399]))) (.s 0 (.s 0 (.s 4 (.s 1 (.s 5 (.w [3836475427644496,
  66832650309954970, 29325624380227583]) (.s 4 (.s 1 (.s 0 (.w [29275048488502189, 66702698055866791,
  54335322024050687, 3909040332991139]) (.w [3968963725185572, 9731417720490795, 67239259933494008, 54308491295759565,
  29254509613723435, 29267970055849499, 46227866878214143])) (.w [54291960034230271, 67311347078156016,
  4114098066109969, 29232125412185402])) (.s 0 (.s 4 (.w [54282751624347647, 67177893143412042, 4036788833150086,
  1840995312053953, 29137623793271085]) (.s 3 (.w [54301443322019839, 1844375957436778, 4073622882762391,
  46238252850407813, 67183391063305172, 29126640488705261]) (.w [67081343741325806, 54288386621439999,
  3748442658397158, 29121698745011708]))) (.s 4 (.s 3 (.s 5 (.w [66885355897392485, 54375110601080831,
  29246362414864060]) (.s 3 (.s 3 (.s 0 (.w [46223591531818074, 4089290768286559, 67236442271081657,
  29148345325675645, 9695214933759802, 54302542833647615]) (.w [9659942985441114, 1864430148746087, 9722251740934384,
  4008957933588177, 46227729439260671, 54294078419834491, 67231082189523697, 29154873835384538])) (.w
  [9697005362216959, 1845187440291765, 46231639840405822, 54290305095186657, 67209504425133607, 4028199465863674,
  29125875411209594])) (.w [67075432414823399, 46218575160409675, 54321853006610431, 9707851594325394,
  4109975700333026, 67327908042946990, 29179617940702987]))) (.w [67120307558212369, 9699034454975048,
  46118559396379841, 54296220641787903, 4106470949970204, 29180855822588465])) (.s 3 (.s 3 (.s 3 (.s 0 (.s 3 (.w
  [46237245141131895, 54292922106904575, 67198852510578771, 9691478564711740, 29154813413328215]) (.s 0 (.s 4 (.s 5
  (.w [66841581418889433, 54395039249334271, 29225130124890619]) (.s 4 (.s 0 (.s 4 (.w [46233068401296855,
  4092176916004326, 54291547717369855, 67211771983773385, 9679061239160205, 29133433296516542]) (.s 3 (.s 3 (.w
  [46232713249265826, 54290104608358399, 67206755178509275, 9678224742596336, 29132543525170397, 4091489119517397])
  (.s 0 (.w [46233193103544039, 4095133058628168, 54290654364172287, 67213971160724887, 1844193480163942,
  29133381296940709]) (.s 4 (.s 0 (.s 4 (.s 2 (.w [66935313597118462, 29267151617575232, 54320822214459391]) (.s 2 (.w
  [67202013757959505, 54291478997893119, 4088053344468849, 9681048134961548, 29179188349477842]) (.w
  [29182412990709759]))) (.w [46233281995752338, 4094514470051054, 54290602459058232, 67213766698787847,
  29132179053215743, 1844204693647862])) (.w [54291115424097084, 4093757537952628, 67214039808780654,
  29132126617953992, 46233217131697882, 1844158594829501, 9679825493032959])) (.w [46233361880497195,
  4094445128260465, 54290578635265345, 67213833814856474, 9680031651463167, 1844166168744128, 29133370749317371]))))
  (.w [46233360801299672, 1844303079584185, 54289480569984946, 67213284072542454, 4095819527341320, 9679000859312127,
  29130278138877634]))) (.w [67212321781241627, 4093482530443652, 46233076783143773, 9679275737219071,
  29132467812300640, 54294547481126163])) (.w [46229990552679481, 1849218287479846, 54335827095493246,
  67203184071155396, 4099050041873597, 29165026963095551]))) (.w [46241129737224191, 1848862899845137,
  54334237318759818, 67358970072593074, 4123582514778073, 29173121009285414])) (.w [67198715762733522,
  46235212513204326, 54292781846170234, 4078776679390932, 9686147684892671, 29161960938228619]))) (.w
  [9717054129044880, 4102209947902105, 46203952500310015, 54299010541078306, 67244345467200717, 9671321190437265,
  29197415978988805])) (.w [67202289515226936, 1878105470423700, 54291135400509439, 9694796895007815,
  4097193980499823, 46236165439472440, 29127601535037401])) (.w [67199334549254751, 54311407646146559,
  9711614717850359, 4073416737816896, 46212168635685141, 29164230347193622])) (.w [67079695119812509,
  54283713697021951, 3773731359631268, 29141017822545998])))))) (.w [54267427181035519, 29209650655826964])) (.w
  [67054612489116645, 54261036269699071, 18540267492232725, 4145434241763709, 29092782991771516])) (.s 1 (.s 4 (.s 1
  (.s 5 (.w [66804821613550468, 3782735682688681, 29358541009584127]) (.s 1 (.w [29318762171608945, 3981882454696636,
  66722351354804243, 9717945040892493, 46161827461070847, 4130659064493139, 67320417763378460]) (.w
  [54288953272477339, 29316098516828096, 4167012519326234, 46085205244510207, 9720182223151276, 67427758046227296,
  28969658459579578, 1877897795600509]))) (.w [67312516635311305, 54318210874343423, 4115403611622275,
  29273378468329379])) (.w [29140356670947327, 66930853432215170])) (.w [67182223807587307, 37554418153238518,
  54279109492080639, 29155885015760833]))) (.s 1 (.w [29334297730306337, 9658728613675007, 46114625295718396,
  37556163590044363, 67162982700970083]) (.w [67090552108010771, 37552857574014975, 29179376997529994])))) (.s 5 (.s 3
  (.s 4 (.s 0 (.s 0 (.s 4 (.s 0 (.w [4205838231765632, 1797704607133756, 46175395743225275, 29292718123802441,
  29422529121435264, 54274230409232383]) (.w [46091572518622684, 4085647775340629, 29271544097211642,
  46189873826857300, 9686124043716715, 29357593604743379, 54273749372895231])) (.s 0 (.s 5 (.w [54287961262048154,
  1874533994105962, 29165725100445431, 9692518929053167, 4155261168036392, 46178182696534015, 1928421777010206,
  29226545025896618]) (.w [4207006854442988, 2051632663884238, 29455098635125950, 29118588322663043, 1867322252352048,
  46118259312820223, 9538443420677466, 54211473180923394])) (.s 4 (.w [29269078089854741, 1929166667323219,
  54267693920935595, 9679744660227556, 46172341541011455, 29291002100218955]) (.w [46223056514842623,
  1926486282942340, 2006684423657311, 4029985217190568, 9694715667385169, 29179613422082087, 54298036410160897,
  29374487921830742])))) (.s 1 (.w [46143181833415770, 29306796630041862, 54475525343345808, 54300346655323056,
  30027250391781742, 9651787946524671]) (.w [54228325798772735, 29496885914681962]))) (.w [46187947974653952,
  1752976720537097, 46034399799938304, 37450700803946615, 29494677503059325, 9637906612223999])) (.s 0 (.w
  [1923133402267249, 46206976047032631, 1943812898531424, 29073453037475133, 9600523216879615]) (.w
  [46201289024259685, 54070153944714359, 1769877569631986, 9567537868046335]))) (.s 4 (.s 1 (.s 5 (.s 2 (.w
  [18503897893252219, 3987172834298802, 9728351489334422, 54238702439759871, 1957681336653163, 67430918525900743]) (.s
  3 (.s 5 (.s 2 (.s 3 (.s 4 (.w [4123237841858035, 46181422842592423, 67463422331602002, 46081226944934291,
  54286392376286353, 9646290388385791]) (.s 2 (.s 4 (.w [4143166485629898, 9661408673267711, 67324883909465680,
  46220189789745380, 54259083580272752, 54249655380308538]) (.s 5 (.s 3 (.w [1881476411693526, 46233715087695406,
  67254721344011409, 4085923071267846, 54272164902226841, 9667524706697215]) (.s 4 (.s 2 (.w [4146808548229991,
  1863196206117951, 9673974545104360, 67355945296515599, 46228353420904410, 54260555233361919]) (.s 3 (.s 2 (.w
  [4122275814893984, 1894943904883036, 9648970447978495, 67318012082189653, 46245056027315231, 54252140492908112,
  54242785235565792]) (.w [4126124134189581, 1883468020660512, 9652543860768767, 67317668491409415, 46244643075774638,
  54259244834745897])) (.w [9654055689256959, 1889377815265708, 67306948288878369, 4137187990106981,
  46246224076167212, 54255672069363886]))) (.w [1904843965970539, 9654811603501055, 67320142534766615,
  4148320543815567, 54253749429484619]))) (.s 4 (.s 5 (.s 3 (.w [4094512874766513, 1864089619780472,
  67150954807352599, 46226639868035699, 54263986548668834, 9668280620941311]) (.s 0 (.s 0 (.s 0 (.w [4133820808924746,
  1900798297637421, 54237946525515775]) (.s 1 (.w [46249276353585773, 67240633896414709, 1889381650996759,
  9648626850594815, 4129697840669712, 54246574204095604]) (.w [54223515435401215]))) (.w [67323097409191361,
  9618252841877503])) (.w [9629316677631999]))) (.s 0 (.s 0 (.s 0 (.w [1917619620057775, 54236365977550847]) (.w
  [46232226708073822, 67356632562302830, 9647758380779052, 1909311649782907, 54235403904876543])) (.w
  [46217308976231578, 9612892722692095])) (.w [9624162716876799]))) (.s 5 (.s 0 (.s 0 (.s 0 (.w [4131965411594592,
  1915706753561635, 67246131511182345, 9634383782931300, 54237053172318207]) (.s 1 (.w [67253965458375716,
  4136844612989590, 67108829681850389, 54245267304899795, 1882100572332717, 46267617635806319, 9629247958155263]) (.w
  [29124138874437631]))) (.w [67277673853680881, 9614541990133759])) (.w [9625330947981311])) (.s 0 (.s 0 (.s 0 (.w
  [1929036733817618, 67284339554686176, 54229356590923775]) (.w [46237516587491483, 67354227394074156,
  9638550675487855, 1928484906930752, 54228394518249471])) (.w [67320554811062723, 9605264860774399])) (.w
  [9616328696528895])))))) (.s 4 (.w [4148595320967479, 46257228567416107, 54250704356487288, 9629247958155263]) (.s 4
  (.s 5 (.w [54212261613744112, 4115472759053241, 9629454116585471]) (.s 5 (.s 1 (.w [1909718689604946,
  54241598908823878, 46239633245678578, 4137188571497917, 9640586671816703, 9629814852817289]) (.w [54226099002521828,
  9598392913100799])) (.s 0 (.s 0 (.s 0 (.w [1914402150733115, 4124406536155913, 9639042837507129, 54228394518249471])
  (.w [4164744466045312, 67347080112837360, 46263365818998494, 9629591555538943, 54236001552702370])) (.w
  [9605471019204607])) (.w [9616534854959103])))) (.s 5 (.w [54211848426052235, 4135607554898061, 9621894974144511])
  (.s 0 (.s 0 (.s 0 (.w [9627593274143438, 54227913481912319, 67403979961136200, 4170585924325097, 1906227953587478])
  (.s 1 (.w [54231932472928940, 1920651119452422, 67347698791758237, 4135951271329047, 46252085532690733,
  9616947171819519]) (.w [29140219231993855]))) (.w [9602928398565375])) (.w [9613579917459455]))))))) (.s 4 (.w
  [18557351486788806, 54239250674026558, 46129489689044486, 4027031000766419, 9645878071525375, 67323440866394869,
  37472051348128189]) (.s 2 (.s 5 (.w [29101808291590977, 67320348959134197, 4178763451869816, 46240859384617926,
  54254645358362623, 9626762025819574]) (.s 5 (.s 1 (.w [9640352644356607, 54241588657782783, 4196630765973765,
  1919613083913147, 67368865302563471]) (.w [3902167016346133, 54231061063786686, 9592964074438655])) (.s 0 (.s 0 (.s
  0 (.w [67298770658536531, 1932745426762835, 54217674279878655]) (.w [46256805737287230, 9629729533505499,
  67369208514179852, 1908344517211375, 54236847013887999])) (.w [67128414718841804, 54223424805369228,
  31516126728479273, 4102003511017486, 46213391559255755, 9600523216879615])) (.w [67397039558386541,
  9612686564261887])))) (.s 4 (.w [54217810608277923, 4117809177380715, 9643610328793087, 67450022120535629,
  46218883560269516, 9615163268397807]) (.s 4 (.s 0 (.s 0 (.s 1 (.w [67359656145243320, 46260561036390759,
  9633852163096575, 54231393218807972, 4160690667584532]) (.w [29120084425310207])) (.w [67423084246204432,
  9605608458158079])) (.w [9616809732866047])) (.s 0 (.s 0 (.s 1 (.s 0 (.w [54203792945577983, 9630963610106885,
  67330656440211645, 1942102440279740, 4180550675455722]) (.s 1 (.w [1930480563424737, 54223682242585112,
  67307223208265172, 4181100206483762, 9645328315711487, 46249620155399540, 9619906216151636]) (.w [54200049938384143,
  9604508946530303]))) (.w [29095207974731775])) (.w [9598392913100799])) (.w [9609388029378559]))))))) (.w
  [54182025127504895, 4030673036605110, 9603753032286207])) (.s 0 (.s 3 (.s 0 (.s 1 (.s 0 (.s 1 (.w
  [54214883342498828, 46292830858986257, 46227426783044798, 1901412813885137, 9623269363679231, 4168936970859667]) (.w
  [9431087863247733, 29125450798464724, 4155879300954566, 54226332933947391])) (.s 4 (.w [46130933852265171,
  9610338519365756, 4089496781491268, 54248254447026175]) (.w [54213848103259816, 1927520308020575, 46265512578804504,
  4193263211232670, 9593238952345599]))) (.w [4173127947200421, 9561401707414546, 54209771540054015])) (.w
  [4101865883892448, 67486511989890436, 54307045826025970, 46132245361645656, 9586229565718527])) (.s 0 (.s 1 (.s 0
  (.s 1 (.w [67376354663499408, 46267788146253095, 1917837400975303, 54217225707598540, 9615504062808063,
  4213673501988077]) (.w [9437609206274234, 29089784910359591, 4214016080785995, 54205373493542911])) (.s 1 (.s 4 (.w
  [46206288962519039, 4114511790776320]) (.w [9585980136475300, 54239132261971432, 67384326267360484,
  9616040193241208, 1939206234231115, 46276863865126911, 4206938851002157])) (.w [4215115817308495, 9559291530838015,
  46305541745774656, 67351340806829362, 54204202775706234]))) (.w [4238686390630378, 9545037999654975,
  54189224416509951])) (.s 1 (.w [3954943945104110, 31331202753883901, 54277814441267057, 46156377913369444,
  9585611090427903]) (.w [54223092128534692, 9550220559908863])))) (.w [67286675823555714, 37485867320343229,
  46129841824581455, 9590902490136575]))) (.s 2 (.s 1 (.s 0 (.s 0 (.w [46322896237533653, 4260952402177374,
  9578326825893887, 67473867932556608, 54204652511181451]) (.w [54168883451396095, 4118976990559251, 9567096734520226,
  56727521845801440, 31506712887534390])) (.w [67456206595162111])) (.w [4229340621291100, 30948916335884993,
  29063117562527406, 54248048288595967, 67309078486404584, 9529384541461365])) (.s 1 (.w [4106127335465882,
  46253374877869380, 46079778160394122, 31029661313737938, 54215204874637557, 9576333961068543]) (.w
  [3919415995670242, 30908303031275414, 54181993833856743, 9541561905840127]))))) (.s 0 (.s 3 (.s 0 (.s 0 (.w
  [46242057308763689, 2039801922854584, 46307113419120510, 54118388078598950, 9556680190722047, 4312490997040077,
  4216490009884060, 54178606626290546]) (.w [2026469368324282, 46261444193054032, 4267205124291215, 9555374520664063,
  46305937543022290, 56722362329898664, 54177311746445635])) (.w [9470987003232255, 54160263815000840,
  56698793538731271, 4131896216796942, 46220288880766722])) (.s 1 (.s 0 (.w [56662373679222916, 67528911909826657,
  2037052189940982, 46260989666000895, 4281086767159198, 9580593314395664, 54151961157015902]) (.w [9480116553873600,
  54097773510659372, 4295517707037227, 31437580327480984, 46250475586060287])) (.w [30483685556078359,
  9480104491838282, 54133424201400319]))) (.w [67053167043610113, 9574337727026908, 46201318507066563,
  37358312735375359]))) (.w [66871060386976968, 46238050465089129, 63084685802078207, 29105469365762835,
  37425576414418870])) (.s 5 (.s 2 (.w [29066142375884367, 9660078139241200, 1859352152979076, 54289113507050233,
  54139883832213503, 67260425783637950]) (.s 1 (.s 2 (.s 3 (.s 0 (.s 5 (.s 1 (.s 2 (.w [4150657083452269,
  54227432445575167, 9633850410871609, 1926641957195861, 67314301779209036]) (.s 0 (.w [54187850026975231,
  1905142861467240, 9601746990030784, 67426726715209325, 4203159412927173, 9569864403996768]) (.w
  [9569462013394943]))) (.w [29076040835197058, 54193185501135747, 9544241965432831])) (.s 0 (.s 1 (.s 4 (.s 0 (.s 1
  (.s 5 (.s 1 (.w [67411607987336153, 46309536460729700, 4207419720246760, 54188631691629979, 9575715485777919,
  1951925055595980, 1987989426193649]) (.w [46318670200976545, 31299179075763813, 4230921607179211, 9577708350603263,
  67367696220563559, 54201285063185104, 1976869761706631])) (.s 1 (.w [46346030924664580, 4251056575455779,
  9567262990139391, 67447754363052516, 54184370944151209, 2013501376901359]) (.w [9559910006128639, 54181973460927821,
  4274627110194377, 46281427891266594, 67442806559347748, 2002983144350822]))) (.w [67272450987038400,
  9565725276246920, 54181046798778367])) (.s 1 (.s 1 (.w [9584786456707071, 54179260110646060, 4249063448415888,
  46298008289615407, 67430918125266759, 1981332502478268]) (.w [4240679204499671, 67177755563910788,
  46316216977405535, 9565682442174463])) (.w [54173194045613375, 9554756045373439]))) (.w [9522870208167935,
  2050504413925658])) (.w [54164795584822390, 9509950946541567])) (.w [67158170481540144, 46281014661333182,
  9525687706714111]))) (.w [9553931411652607])) (.s 1 (.s 1 (.s 1 (.s 0 (.s 0 (.s 4 (.s 0 (.s 4 (.w [4292219991867994,
  46304459527564952, 2002639589344251, 9543829648572415, 54148776482766083, 67476273416926505]) (.w [4343415790145412,
  2030705653265781, 9530154472701951, 67283859278066797])) (.w [4293250584625269, 2007791793119403, 54147320828793660,
  9547128183455743, 46336278480719073, 67487543331557238])) (.w [2088384898007039, 67275341500351878])) (.w
  [9547677939269631, 67249844527147982])) (.w [67194591547228159])) (.s 4 (.w [2065849575325653, 54153559008083967,
  67500806125693884, 4341353636854952, 9541767678213620, 46277624257130157]) (.w [2077114903822335,
  67272180273115603]))) (.w [4329877720741923, 67550490508259406, 54144899225158235, 2038639592427022,
  9542042942177279])) (.w [67223248056151006, 4006758144251830, 54132599388007741, 9505552900030463]))) (.s 1 (.w
  [4359495130876583, 2051832503303689, 31474207606504097, 4277375634453982, 9528299046830079]) (.w [4117533864360089,
  54110366965472124, 9502597962530815]))) (.w [29024159403673046, 4120969757929703, 54069906197964895,
  9478271267766271]))) (.s 1 (.s 4 (.s 1 (.s 0 (.s 3 (.s 0 (.s 4 (.s 1 (.w [4387945433117281, 2018924209760153,
  9536201786654719, 28866234900413457, 54147171993136316, 46330454670788324]) (.w [46391095208194697,
  9527335899150203, 4249062946005142, 54145312670875647])) (.s 2 (.w [46339329869479935]) (.w [9482325716893695,
  54143342229577998, 4379080080613308, 2093424050149116]))) (.w [67084090846763332, 46269411476376384,
  9517166491598847])) (.s 0 (.s 1 (.s 4 (.s 0 (.s 0 (.w [1944425723493940, 2102827109362764, 46298373061345279,
  4311392930175962, 9571515275956845, 54115203210277823]) (.w [2071763246955435, 4389388797051314, 54107861504411797,
  46386672323039277, 9521976854970367, 31480873489292891, 2025992010286457])) (.w [9492200308462569, 9520288110734677,
  31350306476004005, 2091214424619132, 31511247483618861, 4385471810877327, 54115145428796716, 46345789500293119]))
  (.s 0 (.s 5 (.s 2 (.w [46405987761913855]) (.s 2 (.w [67551589972431605, 54087450871463935, 4370078118319811,
  9519754309758525, 2050067628787048]) (.w [31455722291122662, 9470231088988159, 2055553732836168, 46308630548744974,
  46396386744581038, 54075851384661999, 4390625682629838]))) (.w [4484083656855182, 54090341403778847,
  31344052955433117, 40455019021247256, 9439994519224319, 46374772349313618, 67495170679689981, 2092112136055408]))
  (.s 5 (.w [9464046336081919, 46361012692657464, 4437148676613739, 2034178790719758, 9516349942694160,
  46275508118805293, 67458199814946237]) (.w [4487245044478601, 56509469866024172, 31451530353733152,
  2104203283136386, 9454494328815615, 46386731731679777])))) (.s 2 (.w [46394580328775679]) (.s 2 (.w
  [9501807067599511, 67448716430754114, 54095422330765311]) (.w [4210579947015549, 31280075109863809,
  46329300641130635, 54064632499209139, 9460679081721855])))) (.w [9429205561376767, 56538540894727112,
  46251751175905343, 31508636409722811]))) (.w [67097147545484761, 46282811348015752, 9517441369505791])) (.w
  [54126895851110399, 67171845500850123, 46294320772158699, 9472216030002492])) (.s 2 (.w [2155390720790097,
  54096934159253503, 67373263086879048]) (.s 2 (.w [4401688787396616, 67532897824193153, 54058414561392593,
  2119807261995417, 9444598724165631]) (.s 5 (.w [54058407322693705, 4485801530008256, 67492421975273375,
  2136158349531064, 9447141344804863]) (.w [54056948062778700, 4502637615474039, 67515442830576578, 2115821606926737,
  9418622761959423]))))) (.w [28870910970178346, 67152260575137090, 54073706976116735, 9413386694979737]))))) (.s 4
  (.s 3 (.s 0 (.w [2237373358077256, 46247039612223487, 9519582894859109, 29251974350396267, 30058107801374304]) (.w
  [46176464709615615, 37445617063586241, 9542771796485849, 30174109994219693])) (.s 1 (.s 0 (.s 0 (.w
  [46247932965421055, 40464570992780512, 9416069597823194, 46409908690887363, 29352563267315736, 54094158373156400])
  (.w [30296975107947154, 63054007500819755, 56565755535158105, 9375596534608710, 46283323495940095])) (.w
  [37399973543156771, 9402730146413518, 46259546556989439])) (.w [9468599931631477, 29221103727628908,
  54051304426700799]))) (.s 3 (.s 0 (.w [37356052894477482, 46301000476001610, 54119491933924581, 29975850775381253,
  9461297557012479, 2086219872189055]) (.w [2032879972384632, 46295037979138041, 30294570316186496, 37314633327032659,
  9488098152939519])) (.s 4 (.s 1 (.s 0 (.s 1 (.s 0 (.s 0 (.w [63072604590528242, 2203435645127471, 9431636107432601,
  46380100561504848, 9409689229983743, 46401789662273427, 40520577707224356]) (.w [4467316043055440, 2282727459116550,
  9441575067189247, 56465353060654674, 31337387179076334, 46364059868711296])) (.w [56467483953965096,
  4494597488393785, 9447463403582385, 46344827427618815])) (.w [9420478187831295, 63151853931535383, 4482777853788772,
  28907614252482625, 46397258147013124])) (.w [9382751195103231, 56621619369088538, 46336714968494349])) (.w
  [9401342565573751, 63095680918355967])) (.s 0 (.s 2 (.w [9352377186385919, 63225128537364925, 2094095939312841,
  46457930536952877]) (.s 0 (.w [9370106811383807, 40424300949057666, 46454848822739796, 63140440581946223,
  2209764629967104]) (.w [46436800446755067, 31515714201601568, 63218977232740063, 9349284809932799]))) (.w
  [46386841507674702, 63201034766884700, 9365571325919231]))))))) (.s 5 (.s 0 (.w [28958355782854114,
  67424598446340182, 2599197436226983, 38305072386626069, 2213686418264277, 29096651083743231, 67213490177442969]) (.w
  [38274007175445002, 2909583471876281, 9389760581730303, 29289076753991292, 67167861181531917])) (.s 0 (.w
  [2053409567458377, 9307846965460991, 46552238403017901, 9185354722775120, 67275612202979047, 31379100500835873,
  28720800796598624, 2217273712979744]) (.w [67041003569145557, 1992732773133867, 30941838384394859,
  46555527971524458, 9353957734350847]))))) (.s 3 (.s 4 (.s 5 (.w [36195787494760377, 31310243535479630,
  30197951589129629, 39939555672148152, 9714872426168319, 29349709882760803]) (.w [30141256559674539,
  1958850020635869, 40017620396485134, 2018640070677533, 9564926527930367, 29724756116765755])) (.s 5 (.s 5 (.w
  [29373810164709107, 31494755933086861, 31329622147067299, 55229048475999630, 3237031634235225, 45103203921952767,
  29253507439645890]) (.s 4 (.s 0 (.w [31207304336199756, 55365450844360196, 31330378899874940, 40091356051913440,
  29034803554680831, 29111749743949658]) (.w [45111533419292651, 29014877892579116, 9591589684903935])) (.w
  [28986493762535423, 31043269417718337, 55241540738342757, 45134085579404401, 3032935230144528, 31401847323339653,
  45352420876877480]))) (.s 5 (.s 4 (.w [28749072848239546, 2062214249800348, 39964431479772796, 28804406790669915,
  31201185689649213, 31083469237580166, 9458548777943039]) (.s 5 (.w [31457440389591044, 45338839850941852,
  31046500064977286, 39987795028883738, 1949865397990323, 28671208803270655, 9402448066159583]) (.w
  [31240218005448660, 30827834972617392, 28634073277254686, 2140556585547071, 45464914852874378, 39774078429092669,
  9332036221272063]))) (.w [9181403128266751, 29743232760765215, 2216489917244511, 39861146201105994,
  30666480286535666, 28715535715929332, 9313765002609556])))) (.s 4 (.s 5 (.w [9512562286657535, 4092933292180379,
  29164023844574244]) (.s 4 (.s 0 (.s 0 (.s 1 (.w [4309056529170183, 56479419204485507, 29589369731940351,
  2241355238376337, 4461543984265748, 46244080867328166, 9493564100327717]) (.w [37375510852652481, 54135460015545009,
  30085253567988983, 29173479458734079])) (.s 2 (.w [56499588298081430, 37144670504093123, 56582599804334561,
  9455937437827071, 29793133315261178, 29411469173107607]) (.w [46105752368054271, 9209640845640602, 4095612932038958,
  56318371578095729, 30160775293340164, 29159083464728236]))) (.s 2 (.w [9210748891618717, 30285432672807466,
  56647940008590103, 4494872442910200, 9468100785209343]) (.w [46105703614965697, 82468280533787, 30013162820235000,
  9390035459637247]))) (.s 5 (.s 1 (.w [29794841151329744, 30303984573609698, 2321966592974687, 40420315889285844,
  18754646241834655, 63098086309455629, 9457724144222207]) (.w [9402748562833407, 28998755503496578])) (.s 3 (.w
  [29144219431817569, 2238272146944233, 29895861259522313, 46091630210138327, 9525994668788728, 46274214933550909,
  9379109062836223]) (.s 1 (.s 4 (.s 1 (.s 0 (.s 0 (.w [63073417094505548, 2314961242943491, 40425813528825646,
  9421645751821421, 46369429000290303, 9325177113725616]) (.w [46343481034011722, 9329768478539775])) (.w
  [46320944514879553, 9346742189293567])) (.w [29560579809109619, 63132083357969899, 40231199556422614,
  9304823308484607])) (.s 1 (.w [40371661929874735, 56371966897397274, 2352272364130878, 46431849909910455,
  9347635542491135]) (.w [63178236616254523, 9286956244533247]))) (.w [63179890522344843, 46342910916471716,
  9263385464012799])))))) (.s 5 (.w [45157085848583144, 3208033971622854, 67508845770383439, 9495244978520063,
  28974757324320774]) (.w [9656739363892578, 2268844683404539, 9289017828835327]))))))
set_option maxRecDepth 100000 in
theorem root31 : check ⟨true, true, true, true, true⟩ start tree31 = true := by decide +kernel

end Cover

/-! ### The far field: every phase vector with peak at most `tau` is in the local box -/

namespace Cover

theorem covered_start (g : Signs) : Covered g start :=
  match g with
  | ⟨false, false, false, false, false⟩ => check_sound _ _ _ root0
  | ⟨true, false, false, false, false⟩ => check_sound _ _ _ root1
  | ⟨false, true, false, false, false⟩ => check_sound _ _ _ root2
  | ⟨true, true, false, false, false⟩ => check_sound _ _ _ root3
  | ⟨false, false, true, false, false⟩ => check_sound _ _ _ root4
  | ⟨true, false, true, false, false⟩ => check_sound _ _ _ root5
  | ⟨false, true, true, false, false⟩ => check_sound _ _ _ root6
  | ⟨true, true, true, false, false⟩ => check_sound _ _ _ root7
  | ⟨false, false, false, true, false⟩ => check_sound _ _ _ root8
  | ⟨true, false, false, true, false⟩ => check_sound _ _ _ root9
  | ⟨false, true, false, true, false⟩ => check_sound _ _ _ root10
  | ⟨true, true, false, true, false⟩ => check_sound _ _ _ root11
  | ⟨false, false, true, true, false⟩ => check_sound _ _ _ root12
  | ⟨true, false, true, true, false⟩ => check_sound _ _ _ root13
  | ⟨false, true, true, true, false⟩ => check_sound _ _ _ root14
  | ⟨true, true, true, true, false⟩ => check_sound _ _ _ root15
  | ⟨false, false, false, false, true⟩ => check_sound _ _ _ root16
  | ⟨true, false, false, false, true⟩ => check_sound _ _ _ root17
  | ⟨false, true, false, false, true⟩ => check_sound _ _ _ root18
  | ⟨true, true, false, false, true⟩ => check_sound _ _ _ root19
  | ⟨false, false, true, false, true⟩ => check_sound _ _ _ root20
  | ⟨true, false, true, false, true⟩ => check_sound _ _ _ root21
  | ⟨false, true, true, false, true⟩ => check_sound _ _ _ root22
  | ⟨true, true, true, false, true⟩ => check_sound _ _ _ root23
  | ⟨false, false, false, true, true⟩ => check_sound _ _ _ root24
  | ⟨true, false, false, true, true⟩ => check_sound _ _ _ root25
  | ⟨false, true, false, true, true⟩ => check_sound _ _ _ root26
  | ⟨true, true, false, true, true⟩ => check_sound _ _ _ root27
  | ⟨false, false, true, true, true⟩ => check_sound _ _ _ root28
  | ⟨true, false, true, true, true⟩ => check_sound _ _ _ root29
  | ⟨false, true, true, true, true⟩ => check_sound _ _ _ root30
  | ⟨true, true, true, true, true⟩ => check_sound _ _ _ root31

end Cover

/-! ## C. Elementary estimates and rational evaluation in angle coordinates -/

namespace Loc

theorem sin_lin (α u v M : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |Real.sin (α + u) - Real.sin (α + v) - (u - v) * Real.cos α| ≤ M * |u - v| := by
  have hd : ∀ t ∈ Set.Icc (-M) M, HasDerivWithinAt (fun t => Real.sin (α + t) - t * Real.cos α)
      (Real.cos (α + t) - Real.cos α) (Set.Icc (-M) M) t := by
    intro t _
    have h1 : HasDerivAt (fun t => Real.sin (α + t)) (Real.cos (α + t)) t := by
      simpa using ((hasDerivAt_id t).const_add α).sin
    have h2 : HasDerivAt (fun t => t * Real.cos α) (Real.cos α) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.cos α)
    exact (h1.sub h2).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (-M) M, ‖Real.cos (α + t) - Real.cos α‖ ≤ M := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact abs_le.mpr ht
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (abs_le.mp hv) (abs_le.mp hu)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  convert h using 2
  ring

theorem cos_lin (α u v M : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |Real.cos (α + u) - Real.cos (α + v) + (u - v) * Real.sin α| ≤ M * |u - v| := by
  have h := sin_lin (α + Real.pi / 2) u v M hu hv
  rw [show α + Real.pi / 2 + u = α + u + Real.pi / 2 by ring,
    show α + Real.pi / 2 + v = α + v + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at h
  exact h

theorem abs_combo (α x y : ℝ) : |Real.sin α * x + Real.cos α * y| ≤ |x| + |y| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one α)
  · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one α)

/-- Second-order expansion with a cubic remainder. -/
theorem sin_taylor (α u : ℝ) (hu : |u| ≤ 1) :
    |Real.sin (α + u) - (Real.sin α + u * Real.cos α - u ^ 2 / 2 * Real.sin α)| ≤ |u| ^ 3 / 4 := by
  have h1 := Real.cos_bound hu
  have h2 := Real.sin_bound hu
  have h0 := abs_nonneg u
  have hc : |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 3 * (5 / 96) :=
    h1.trans (by nlinarith [pow_nonneg h0 3])
  have hs : |Real.sin u - u| ≤ |u| ^ 3 * (1 / 6 + 1 / 100) := by
    have e : Real.sin u - u = (Real.sin u - (u - u ^ 3 / 6)) + -(u ^ 3 / 6) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have : |u| ^ 5 ≤ |u| ^ 3 := pow_le_pow_of_le_one h0 hu (by norm_num)
    linarith
  have e : Real.sin (α + u) - (Real.sin α + u * Real.cos α - u ^ 2 / 2 * Real.sin α) =
      Real.sin α * (Real.cos u - (1 - u ^ 2 / 2)) + Real.cos α * (Real.sin u - u) := by
    rw [Real.sin_add]; ring
  rw [e]
  refine (abs_combo _ _ _).trans ?_
  nlinarith [pow_nonneg h0 3]

theorem arctan_lip (s t : ℝ) : |Real.arctan t - Real.arctan s| ≤ |t - s| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
    (f' := fun x => 1 / (1 + x ^ 2)) (C := 1) (s := Set.univ) (x := s) (y := t)
    (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x]))
    trivial trivial
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- The angle with half-angle tangent `t`, in the primary (`2 arctan t`) or reciprocal (`π - 2 arctan t`) chart. -/
noncomputable def ang (r : Bool) (t : ℝ) : ℝ :=
  if r then Real.pi - 2 * Real.arctan t else 2 * Real.arctan t

theorem cos_two_arctan (t : ℝ) : Real.cos (2 * Real.arctan t) = chartCos t := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan, chartCos]
  field_simp
  ring

theorem sin_two_arctan (t : ℝ) : Real.sin (2 * Real.arctan t) = chartSin t := by
  have h := Real.tan_arctan t
  have hc := (Real.cos_arctan_pos t).ne'
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc] at h
  rw [Real.sin_two_mul, h, chartSin, show 2 * (t * Real.cos (Real.arctan t)) * Real.cos (Real.arctan t) =
    2 * t * Real.cos (Real.arctan t) ^ 2 by ring, Real.cos_sq_arctan]
  ring

theorem cos_ang (r : Bool) (t : ℝ) : Real.cos (ang r t) = Cover.cosOf r t := by
  cases r <;> simp [ang, Cover.cosOf, Real.cos_pi_sub, cos_two_arctan]

theorem sin_ang (r : Bool) (t : ℝ) : Real.sin (ang r t) = chartSin t := by
  cases r <;> simp [ang, Real.sin_pi_sub, sin_two_arctan]

theorem ang_lip (r : Bool) (s t : ℝ) : |ang r t - ang r s| ≤ 2 * |t - s| := by
  have h := arctan_lip s t
  have e : |ang r t - ang r s| = 2 * |Real.arctan t - Real.arctan s| := by
    cases r
    · simp only [ang, Bool.false_eq_true, ite_false]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · simp only [ang, ite_true]
      rw [show Real.pi - 2 * Real.arctan t - (Real.pi - 2 * Real.arctan s) =
        -(2 * (Real.arctan t - Real.arctan s)) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [e]
  linarith

theorem ang_injective (r : Bool) (s t : ℝ) (h : ang r s = ang r t) : s = t := by
  apply Real.arctan_injective
  cases r
  · simp only [ang, Bool.false_eq_true, ite_false] at h; linarith
  · simp only [ang, ite_true] at h; linarith

/-! ### Wave and slope as sums -/

noncomputable def wv (ph : Fin 7 → ℝ) (x : ℝ) : ℝ := ∑ n : Fin 7, Real.sin (((n : ℕ) + 1 : ℝ) * x + ph n)
noncomputable def sl (ph : Fin 7 → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) * Real.cos (((n : ℕ) + 1 : ℝ) * x + ph n)

theorem wv_eq (ph : Fin 7 → ℝ) (h : ph 0 = 0) (x : ℝ) :
    wv ph x = wave (ph 1) (ph 2) (ph 3) (ph 4) (ph 5) (ph 6) x := by
  simp only [wv, wave, Fin.sum_univ_seven, h]
  norm_num

theorem sl_eq (ph : Fin 7 → ℝ) (h : ph 0 = 0) (x : ℝ) :
    sl ph x = slope (ph 1) (ph 2) (ph 3) (ph 4) (ph 5) (ph 6) x := by
  simp only [sl, slope, Fin.sum_univ_seven, h]
  norm_num

theorem sum_abs (f b : Fin 7 → ℝ) (h : ∀ n, |f n| ≤ b n) : |∑ n, f n| ≤ ∑ n, b n :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => h n)

/-! ### Exact rational evaluation -/

theorem cast_harmonic (u v : ℚ) (n : ℕ) :
    harmonic (u : ℝ) (v : ℝ) n = (((harmonic u v n).1 : ℝ), ((harmonic u v n).2 : ℝ)) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih => simp only [harmonic, ih]; push_cast; rfl

/-- Cosine and sine of `ang r t`. -/
def cs (r : Bool) (t : ℚ) : ℚ × ℚ :=
  (bif r then -((1 - t ^ 2) / (1 + t ^ 2)) else (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

theorem cs_spec (r : Bool) (t : ℚ) :
    ((cs r t).1 : ℝ) = Real.cos (ang r t) ∧ ((cs r t).2 : ℝ) = Real.sin (ang r t) := by
  rw [cos_ang, sin_ang]
  cases r <;> simp [cs, Cover.cosOf, chartCos, chartSin]

/-- Cosine and sine of `n x + φ` from those of `x` and `φ`. -/
def mode (x p : ℚ × ℚ) (n : ℕ) : ℚ × ℚ :=
  let h := harmonic x.1 x.2 n
  (h.1 * p.1 - h.2 * p.2, h.2 * p.1 + h.1 * p.2)

theorem mode_spec (r s : Bool) (z t : ℚ) (n : ℕ) :
    ((mode (cs r z) (cs s t) n).1 : ℝ) = Real.cos (n * ang r z + ang s t) ∧
      ((mode (cs r z) (cs s t) n).2 : ℝ) = Real.sin (n * ang r z + ang s t) := by
  have h := cast_harmonic (cs r z).1 (cs r z).2 n
  rw [(cs_spec r z).1, (cs_spec r z).2, harmonic_trig] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  rw [Real.cos_add, Real.sin_add, h1, h2, ← (cs_spec s t).1, ← (cs_spec s t).2]
  constructor <;> simp only [mode] <;> push_cast <;> ring

end Loc

/-! ### Rational tables for the contact system

`pt`, `zt` are half-angle tangents close to the optimal phases and contact times; `cc`, `ss` are the cosines and
sines of `(n+1) x_k + θ_n` there, rounded to fourteen decimals; `iv` approximates the inverse of the matrix `mm`. -/

namespace Loc

def pr : Fin 7 → Bool := ![false, false, true, true, true, true, true]
def pt : Fin 7 → ℚ := ![0, 10576132525759/70368744177664, -379464726281/17592186044416, -32943734847065/70368744177664, 4332589103941/8796093022208, -2971863504641/4398046511104, -3730381357613/70368744177664]
def zr : Fin 7 → Bool := ![false, false, true, true, true, false, false]
def zt : Fin 7 → ℚ := ![14136760869169/35184372088832, 62869684301511/70368744177664, 4348544520463/70368744177664, -4553838698231/17592186044416, -32206418375359/35184372088832, -33771796962507/70368744177664, -11099394609329/70368744177664]
def sg : Fin 7 → ℚ := ![1, 1, -1, 1, -1, -1, 1]
def m0 : ℚ := 52788104546957/20000000000000
def cc : Fin 7 → Fin 7 → ℚ :=
  ![![4512539389349/6250000000000, -12649015254753/50000000000000, 17306804999449/25000000000000, 14069729172901/20000000000000, 3038047057207/3125000000000, -87269545828797/100000000000000, -67593009548913/100000000000000],
    ![11221056303411/100000000000000, -19946054904917/20000000000000, 7249566026803/25000000000000, -45533081134803/50000000000000, -49782972190493/50000000000000, 43543940558153/50000000000000, 62973112101383/100000000000000],
    ![-24809785808961/25000000000000, 99867486757333/100000000000000, 94695403700061/100000000000000, -46396814507731/50000000000000, 765066032717/20000000000000, -22534218014309/25000000000000, 36306218300597/50000000000000],
    ![-17488063398709/20000000000000, 25635937830473/100000000000000, 1261911639/160000000000, 97145157048329/100000000000000, -4679313625623/100000000000000, 2910175475097/6250000000000, -43625610618933/50000000000000],
    ![-8820641472177/100000000000000, -49630086066383/50000000000000, -11000764007411/50000000000000, -10832687132237/12500000000000, 24430595544927/25000000000000, 19771766752027/25000000000000, -12255098390479/25000000000000],
    ![62558136882509/100000000000000, 7923215889689/100000000000000, 87759855543061/100000000000000, 90576428418087/100000000000000, -31344823016193/50000000000000, 50670900878493/100000000000000, -3968954423271/4000000000000],
    ![47572460859407/50000000000000, 94687737561139/100000000000000, -31255478115781/50000000000000, -372079757291/400000000000, 78888140678617/100000000000000, -771994896659/1000000000000, 24560604553357/50000000000000]]
def ss : Fin 7 → Fin 7 → ℚ :=
  ![![4324290492043/6250000000000, 96747142863963/100000000000000, -72163647436759/100000000000000, 71070866218377/100000000000000, -23425553570249/100000000000000, 24413246255033/50000000000000, 9212071784587/12500000000000],
    ![4968422258483/5000000000000, -917472268407/12500000000000, 11962898816999/12500000000000, -10328825228111/25000000000000, -4653566361471/50000000000000, 767965326587/1562500000000, 77681317910207/100000000000000],
    ![384759017793/3125000000000, 643295820049/12500000000000, -6427380549127/20000000000000, -18636941904057/50000000000000, -49963403729979/50000000000000, -43305245591469/100000000000000, -22002028243/32000000000],
    ![-48520005812741/100000000000000, 19331630755373/20000000000000, 24999222438599/25000000000000, -23723795270897/100000000000000, 24972615031261/25000000000000, 3539922021347/4000000000000, -24429615185779/50000000000000],
    ![-99610221784811/100000000000000, -758849427623/6250000000000, -48774821283663/50000000000000, -49897744715411/100000000000000, 21221122051461/100000000000000, 30599165969251/50000000000000, -87160776815233/100000000000000],
    ![-78015892674437/100000000000000, -99685619072991/100000000000000, 23969813073223/50000000000000, 21189092801623/50000000000000, -77910257863353/100000000000000, -4310585750267/5000000000000, -12434849868357/100000000000000],
    ![-3847572024831/12500000000000, -16079741567831/50000000000000, 1219589089257/1562500000000, 2294091330523/6250000000000, 15363636573641/25000000000000, 31781436387161/50000000000000, 43551999999697/50000000000000]]
def iv : Fin 7 → Fin 7 → ℚ :=
  ![![-3630130398031/25000000000000, -12053165704251/50000000000000, -44720629399/4000000000000, -14134990242163/50000000000000, -1421956338743/20000000000000, -8797432801543/100000000000000, -1004871017801/6250000000000],
    ![-9578383759283/25000000000000, -9480616278371/50000000000000, -60131230110203/100000000000000, 24093463505253/25000000000000, -5210017261219/100000000000000, 6439309626633/20000000000000, -5954387188881/100000000000000],
    ![18604193415587/100000000000000, 1967243534297/12500000000000, -10094362669569/10000000000000, 20336312888647/20000000000000, -5317487215943/25000000000000, 70446479292207/100000000000000, -84256609865943/100000000000000],
    ![-1320009731663/10000000000000, -12033642434627/25000000000000, -59710126532751/100000000000000, 112741556646193/100000000000000, 8644239407983/100000000000000, 144365543521883/100000000000000, -144706545988169/100000000000000],
    ![-4881724726743/100000000000000, -41781319771321/100000000000000, -54618019288681/50000000000000, 10213579190981/6250000000000, -57535530525887/100000000000000, 179453422337351/100000000000000, -129436075791733/100000000000000],
    ![-57511997621193/100000000000000, -1517914758751/12500000000000, -12087001806887/10000000000000, 218375682921109/100000000000000, -56010895811419/100000000000000, 169982382775199/100000000000000, -141821836124817/100000000000000],
    ![-7914801993171/20000000000000, -35632771406847/100000000000000, -142425283791653/100000000000000, 36065119008057/20000000000000, -1075529685313/10000000000000, 16375303957443/6250000000000, -1671430440171/781250000000]]
def hh : Fin 7 → ℚ := ![-1431771320638999/25000000000000, -5613391604788501/100000000000000, 2069734028332701/25000000000000, -4147592926881989/100000000000000, 3361697346579013/100000000000000, 5027936594322009/100000000000000, -4611537632247311/50000000000000]
def pp : Fin 7 → Fin 7 → ℚ :=
  ![![0, 0, 0, 0, 0, 0, 0],
    ![29706261340267/4000000000000, 1277570932145219/100000000000000, 0, 323368648651561/20000000000000, 188590833111193/50000000000000, 63169583164033/12500000000000, 429389747315121/50000000000000],
    ![1329635930420037/100000000000000, 438451037107293/20000000000000, 0, 265412717628347/10000000000000, 310329716281767/50000000000000, 172950167815597/20000000000000, 1367391294184727/100000000000000],
    ![38115038922213/5000000000000, 247863576322511/20000000000000, 0, 12676273305611/781250000000, 388358004851201/100000000000000, 61421208441647/10000000000000, 356985769346709/50000000000000],
    ![353462469778713/25000000000000, 1156767250160509/50000000000000, 0, 91423236844477/3125000000000, 39820479300959/6250000000000, 1039009042914537/100000000000000, 9009144775591/625000000000],
    ![1512318955830729/100000000000000, 518804199532787/20000000000000, 0, 2619741663419/80000000000, 356318052605937/50000000000000, 280270840803921/25000000000000, 798191541081421/50000000000000],
    ![1810211591314661/100000000000000, 1517649969834769/50000000000000, 0, 3781670251746849/100000000000000, 111870975180271/12500000000000, 11061757897449/800000000000, 917121658442579/50000000000000]]
def pm : Fin 7 → Fin 7 → ℚ :=
  ![![0, 0, 0, 0, 0, 0, 0],
    ![91455250683707/100000000000000, 53592385985307/50000000000000, 100348291289/156250000000, 7087667984309/100000000000000, 31230156736207/100000000000000, 0, 64795876649899/100000000000000],
    ![48835296707257/50000000000000, 88648169823389/50000000000000, 109896269369861/100000000000000, 62346816917007/50000000000000, 78202363143827/100000000000000, 0, 213002578275159/100000000000000],
    ![125740657012857/50000000000000, 443718567322043/100000000000000, 78056722964531/100000000000000, 8779194167003/2500000000000, 54013506250153/50000000000000, 0, 102136219901317/25000000000000],
    ![301076916279993/100000000000000, 533511551628863/100000000000000, 132041754107579/100000000000000, 16529787285901/4000000000000, 202563595620603/100000000000000, 0, 91480002407051/20000000000000],
    ![338074852154721/100000000000000, 477921431438141/100000000000000, 71236056504659/50000000000000, 32785169410313/10000000000000, 38676958693357/20000000000000, 0, 452476771655707/100000000000000],
    ![472023721249673/100000000000000, 47097922821237/6250000000000, 87860996389607/50000000000000, 132322012554451/20000000000000, 111249294332379/50000000000000, 0, 692775682368249/100000000000000]]
def ww : Fin 7 → ℚ := ![0, 54, 91, 54, 98, 109, 128]

/-- Row `k` of the linearized contact conditions; column 0 is the peak value. -/
def mm (k n : Fin 7) : ℚ := if n = 0 then -1 else sg k * cc k n

theorem table (k n : Fin 7) :
    |(mode (cs (zr k) (zt k)) (cs (pr n) (pt n)) (n + 1)).1 - cc k n| ≤ 1 / 10 ^ 13 ∧
      |(mode (cs (zr k) (zt k)) (cs (pr n) (pt n)) (n + 1)).2 - ss k n| ≤ 1 / 10 ^ 13 := by
  revert k n; decide +kernel

theorem sg_abs (k : Fin 7) : |sg k| = 1 := by revert k; decide +kernel

theorem table_size (k n : Fin 7) : |cc k n| ≤ 1 ∧ |ss k n| ≤ 1 := by revert k n; decide +kernel

theorem value_table (k : Fin 7) : |sg k * ∑ n, ss k n - m0| ≤ 1 / 10 ^ 12 := by revert k; decide +kernel

theorem slope_table (k : Fin 7) : |∑ n : Fin 7, ((n : ℕ) + 1 : ℚ) * cc k n| ≤ 1 / 10 ^ 11 := by
  revert k; decide +kernel

theorem curve_table (k : Fin 7) :
    |(∑ n : Fin 7, ((n : ℕ) + 1 : ℚ) ^ 2 * ss k n) + hh k| ≤ 1 / 10 ^ 11 ∧ 33 ≤ |hh k| ∧ |hh k| ≤ 100 ∧
      sg k * hh k ≤ -(33 + 1 / 2) := by
  revert k; decide +kernel

theorem mixed_table (k : Fin 7) :
    (∑ n : Fin 7, if n = 0 then 0 else ((n : ℕ) + 1 : ℚ) * |ss k n|) ≤ 12 / 25 * |hh k| := by
  revert k; decide +kernel

theorem inverse_table (i j : Fin 7) :
    |(∑ k, iv i k * mm k j) - if i = j then 1 else 0| ≤ 1 / 10 ^ 12 ∧
      |(∑ k, mm i k * iv k j) - if i = j then 1 else 0| ≤ 1 / 10 ^ 12 := by
  revert i j; decide +kernel

theorem inverse_size (i : Fin 7) : ∑ k, |iv i k| ≤ 9 := by revert i; decide +kernel

theorem cert_nonneg (i k : Fin 7) : 0 ≤ pp i k ∧ 0 ≤ pm i k := by revert i k; decide +kernel

theorem cert_table (i : Fin 7) (hi : i ≠ 0) (n : Fin 7) (hn : n ≠ 0) :
    |(∑ k, pp i k * mm k n) - if i = n then 1 else 0| ≤ 1 / 10 ^ 10 ∧
      |(∑ k, pm i k * mm k n) + if i = n then 1 else 0| ≤ 1 / 10 ^ 10 := by
  revert i n; decide +kernel

theorem cert_size (i : Fin 7) (hi : i ≠ 0) : ∑ k, pp i k ≤ ww i ∧ ∑ k, pm i k ≤ ww i := by
  revert i; decide +kernel

theorem cert_total : (∑ i, ww i) * (1001 / 1000000) ≤ 9 / 10 := by decide +kernel

theorem ww_nonneg (i : Fin 7) : 0 ≤ ww i := by revert i; decide +kernel

theorem m0_size : 263 / 100 ≤ m0 ∧ m0 ≤ 264 / 100 := by decide +kernel

end Loc

/-! ## D. The contact point: existence and uniqueness by a contraction

Unknowns are `p 0` (peak minus `m0`), `p n` for `n ≥ 1` (phase of harmonic `n+1` minus its reference value), and `y k`
(contact time minus its reference value). -/

namespace Loc

theorem cast_abs_le {a b : ℚ} (h : |a| ≤ b) : |(a : ℝ)| ≤ (b : ℝ) := by
  have := (Rat.cast_le (K := ℝ)).mpr h
  rwa [Rat.cast_abs] at this

noncomputable def ph0 (n : Fin 7) : ℝ := ang (pr n) (pt n)
noncomputable def x0 (k : Fin 7) : ℝ := ang (zr k) (zt k)
noncomputable def al (k n : Fin 7) : ℝ := ((n : ℕ) + 1 : ℝ) * x0 k + ph0 n

theorem ph0_zero : ph0 0 = 0 := by simp [ph0, ang, pr, pt]

theorem al_cos (k n : Fin 7) : |Real.cos (al k n) - cc k n| ≤ 1 / 10 ^ 13 := by
  have h := cast_abs_le (table k n).1
  have e := (mode_spec (zr k) (pr n) (zt k) (pt n) (n + 1)).1
  push_cast at e h
  rw [al, x0, ph0, ← e]
  exact h

theorem al_sin (k n : Fin 7) : |Real.sin (al k n) - ss k n| ≤ 1 / 10 ^ 13 := by
  have h := cast_abs_le (table k n).2
  have e := (mode_spec (zr k) (pr n) (zt k) (pt n) (n + 1)).2
  push_cast at e h
  rw [al, x0, ph0, ← e]
  exact h

/-- The phase offsets: harmonic 1 has no phase unknown. -/
noncomputable def dl (p : Fin 7 → ℝ) (n : Fin 7) : ℝ := if n = 0 then 0 else p n
noncomputable def phs (p : Fin 7 → ℝ) (n : Fin 7) : ℝ := ph0 n + dl p n

theorem phs_zero (p : Fin 7 → ℝ) : phs p 0 = 0 := by simp [phs, dl, ph0_zero]

theorem dl_abs (p : Fin 7 → ℝ) (r : ℝ) (h : ∀ n, |p n| ≤ r) (n : Fin 7) : |dl p n| ≤ r := by
  unfold dl
  split
  · rw [abs_zero]; exact (abs_nonneg _).trans (h n)
  · exact h n

theorem dl_sub (p q : Fin 7 → ℝ) (D : ℝ) (h : ∀ n, |p n - q n| ≤ D) (n : Fin 7) :
    |dl p n - dl q n| ≤ D := by
  unfold dl
  split
  · rw [sub_zero, abs_zero]; exact (abs_nonneg _).trans (h n)
  · exact h n

theorem arg_eq (p : Fin 7 → ℝ) (y : ℝ) (k n : Fin 7) :
    ((n : ℕ) + 1 : ℝ) * (x0 k + y) + phs p n = al k n + (((n : ℕ) + 1 : ℝ) * y + dl p n) := by
  unfold al phs; ring

/-- Height error and slope at the `k`-th contact. -/
noncomputable def E (p : Fin 7 → ℝ) (y : ℝ) (k : Fin 7) : ℝ :=
  sg k * wv (phs p) (x0 k + y) - (m0 + p 0)
noncomputable def F (p : Fin 7 → ℝ) (y : ℝ) (k : Fin 7) : ℝ := sl (phs p) (x0 k + y)

theorem shift_abs (n : Fin 7) (a b r : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |((n : ℕ) + 1 : ℝ) * a + b| ≤ ((n : ℕ) + 2 : ℝ) * r := by
  have hn : (0 : ℝ) ≤ (n : ℕ) + 1 := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hn]
  nlinarith [mul_le_mul_of_nonneg_left ha hn]

theorem sg_real (k : Fin 7) : |(sg k : ℝ)| = 1 := by rw [← Rat.cast_abs, sg_abs, Rat.cast_one]

theorem E_lip (k : Fin 7) (p q : Fin 7 → ℝ) (y z r D : ℝ) (hp : ∀ n, |p n| ≤ r) (hq : ∀ n, |q n| ≤ r)
    (hy : |y| ≤ r) (hz : |z| ≤ r) (hD : ∀ n, |p n - q n| ≤ D) (hyz : |y - z| ≤ D) :
    |E p y k - E q z k - ∑ n, (mm k n : ℝ) * (p n - q n)| ≤ (203 * r + 1 / 10 ^ 10) * D := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hyz
  let t : Fin 7 → ℝ := fun n =>
    sg k * (Real.sin (al k n + (((n : ℕ) + 1 : ℝ) * y + dl p n)) -
      Real.sin (al k n + (((n : ℕ) + 1 : ℝ) * z + dl q n))) -
      sg k * cc k n * (dl p n - dl q n) - sg k * (((n : ℕ) + 1 : ℝ) * cc k n) * (y - z)
  have ht : ∀ n, |t n| ≤ (((n : ℕ) + 2 : ℝ) ^ 2 * r + ((n : ℕ) + 2 : ℝ) / 10 ^ 13) * D := by
    intro n
    have h1 := sin_lin (al k n) _ _ _ (shift_abs n y (dl p n) r hy (dl_abs p r hp n))
      (shift_abs n z (dl q n) r hz (dl_abs q r hq n))
    have h2 := shift_abs n (y - z) (dl p n - dl q n) D hyz (dl_sub p q D hD n)
    have h3 := al_cos k n
    set u := ((n : ℕ) + 1 : ℝ) * y + dl p n
    set v := ((n : ℕ) + 1 : ℝ) * z + dl q n
    have huv : u - v = ((n : ℕ) + 1 : ℝ) * (y - z) + (dl p n - dl q n) := by simp only [u, v]; ring
    rw [← huv] at h2
    have hc : (0 : ℝ) ≤ (n : ℕ) + 2 := by positivity
    have e : t n = sg k * ((Real.sin (al k n + u) - Real.sin (al k n + v) - (u - v) * Real.cos (al k n)) +
        (u - v) * (Real.cos (al k n) - cc k n)) := by
      simp only [t]
      rw [show (u - v) * (Real.cos (al k n) - cc k n) = (u - v) * Real.cos (al k n) - (u - v) * cc k n by ring]
      nth_rw 3 [huv]
      ring
    rw [e, abs_mul, sg_real, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (u - v)]
    have h4 := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc _ ≤ _ := add_le_add h5 h4
      _ = _ := by ring
  have hs := sum_abs t _ ht
  have hsl : |(∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) * cc k n)| ≤ 1 / 10 ^ 11 := by
    have := cast_abs_le (slope_table k)
    push_cast at this
    exact this
  have e : E p y k - E q z k - ∑ n, (mm k n : ℝ) * (p n - q n) =
      ∑ n, t n + sg k * ((∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) * cc k n) * (y - z)) := by
    have em : ∑ n, (mm k n : ℝ) * (p n - q n) =
        ∑ n, (sg k : ℝ) * cc k n * (dl p n - dl q n) - (p 0 - q 0) := by
      simp only [Fin.sum_univ_seven, mm, dl]
      norm_num
      ring
    rw [em]
    simp only [E, wv, arg_eq, t, Fin.sum_univ_seven]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, sg_real, one_mul, abs_mul]
  have h6 := mul_le_mul hsl hyz (abs_nonneg _) (by positivity)
  refine (add_le_add hs h6).trans ?_
  simp only [Fin.sum_univ_seven]
  norm_num
  nlinarith

theorem F_lip (k : Fin 7) (p q : Fin 7 → ℝ) (y z r D : ℝ) (hp : ∀ n, |p n| ≤ r) (hq : ∀ n, |q n| ≤ r)
    (hy : |y| ≤ r) (hz : |z| ≤ r) (hD : ∀ n, |p n - q n| ≤ D) (hyz : |y - z| ≤ D) :
    |F p y k - F q z k - hh k * (y - z)| ≤ (12 / 25 * |(hh k : ℝ)| + 1092 * r + 1 / 10 ^ 9) * D := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hyz
  let t : Fin 7 → ℝ := fun n =>
    ((n : ℕ) + 1 : ℝ) * (Real.cos (al k n + (((n : ℕ) + 1 : ℝ) * y + dl p n)) -
      Real.cos (al k n + (((n : ℕ) + 1 : ℝ) * z + dl q n))) + ((n : ℕ) + 1 : ℝ) ^ 2 * ss k n * (y - z)
  have ht : ∀ n, |t n| ≤ (((n : ℕ) + 1 : ℝ) * ((n : ℕ) + 2 : ℝ) ^ 2 * r +
      ((n : ℕ) + 1 : ℝ) * ((n : ℕ) + 2 : ℝ) / 10 ^ 13 +
      if n = 0 then 0 else ((n : ℕ) + 1 : ℝ) * |(ss k n : ℝ)|) * D := by
    intro n
    have h1 := cos_lin (al k n) _ _ _ (shift_abs n y (dl p n) r hy (dl_abs p r hp n))
      (shift_abs n z (dl q n) r hz (dl_abs q r hq n))
    have h2 := shift_abs n (y - z) (dl p n - dl q n) D hyz (dl_sub p q D hD n)
    have h3 := al_sin k n
    have h7 : |(dl p n - dl q n) * ss k n| ≤ (if n = 0 then 0 else |(ss k n : ℝ)|) * D := by
      by_cases hn : n = 0
      · simp [hn, dl]
      · rw [ite_eq_right hn, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (dl_sub p q D hD n) (abs_nonneg _)
    set u := ((n : ℕ) + 1 : ℝ) * y + dl p n
    set v := ((n : ℕ) + 1 : ℝ) * z + dl q n
    have huv : u - v = ((n : ℕ) + 1 : ℝ) * (y - z) + (dl p n - dl q n) := by simp only [u, v]; ring
    rw [← huv] at h2
    have hc : (0 : ℝ) ≤ (n : ℕ) + 2 := by positivity
    have hc1 : (0 : ℝ) ≤ (n : ℕ) + 1 := by positivity
    have e : t n = ((n : ℕ) + 1 : ℝ) *
        ((Real.cos (al k n + u) - Real.cos (al k n + v) + (u - v) * Real.sin (al k n)) +
        (-((u - v) * (Real.sin (al k n) - ss k n)) + -((dl p n - dl q n) * ss k n))) := by
      simp only [t]
      rw [show (u - v) * (Real.sin (al k n) - ss k n) = (u - v) * Real.sin (al k n) - (u - v) * ss k n by ring]
      nth_rw 3 [huv]
      ring
    rw [e, abs_mul, abs_of_nonneg hc1]
    have h4 : |(u - v) * (Real.sin (al k n) - ss k n)| ≤ ((n : ℕ) + 2 : ℝ) * D * (1 / 10 ^ 13) := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h9 := abs_add_le (-((u - v) * (Real.sin (al k n) - ss k n))) (-((dl p n - dl q n) * ss k n))
    rw [abs_neg, abs_neg] at h9
    have h8 := (abs_add_le (Real.cos (al k n + u) - Real.cos (al k n + v) + (u - v) * Real.sin (al k n))
      (-((u - v) * (Real.sin (al k n) - ss k n)) + -((dl p n - dl q n) * ss k n))).trans
      (add_le_add h5 (h9.trans (add_le_add h4 h7)))
    refine (mul_le_mul_of_nonneg_left h8 hc1).trans (le_of_eq ?_)
    split <;> ring
  have hs := sum_abs t _ ht
  have hcv : |(∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) ^ 2 * ss k n) + hh k| ≤ 1 / 10 ^ 11 := by
    have := cast_abs_le (curve_table k).1
    push_cast at this
    exact this
  have hmx : (∑ n : Fin 7, if n = 0 then 0 else ((n : ℕ) + 1 : ℝ) * |(ss k n : ℝ)|) ≤ 12 / 25 * |(hh k : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).mpr (mixed_table k)
    push_cast [Rat.cast_abs] at this
    exact this
  have e : F p y k - F q z k - hh k * (y - z) =
      ∑ n, t n + -(((∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) ^ 2 * ss k n) + hh k) * (y - z)) := by
    simp only [F, sl, arg_eq, t, Fin.sum_univ_seven]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  have h6 := mul_le_mul hcv hyz (abs_nonneg _) (by positivity)
  refine (add_le_add hs h6).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have h9 := mul_le_mul_of_nonneg_right hmx hD0
  have h10 : (∑ n : Fin 7, (((n : ℕ) + 1 : ℝ) * ((n : ℕ) + 2 : ℝ) ^ 2 * r +
      ((n : ℕ) + 1 : ℝ) * ((n : ℕ) + 2 : ℝ) / 10 ^ 13)) = 1092 * r + 168 / 10 ^ 13 := by
    simp only [Fin.sum_univ_seven]
    norm_num
    ring
  rw [h10]
  nlinarith

abbrev X := (Fin 7 → ℝ) × (Fin 7 → ℝ)

/-- The preconditioned Newton map. -/
noncomputable def T (v : X) : X :=
  (fun i => v.1 i - ∑ k, (iv i k : ℝ) * E v.1 (v.2 k) k, fun k => v.2 k - F v.1 (v.2 k) k / hh k)

theorem dist_iff (v w : X) (D : ℝ) (hD : 0 ≤ D) :
    dist v w ≤ D ↔ ∀ i, |v.1 i - w.1 i| ≤ D ∧ |v.2 i - w.2 i| ≤ D := by
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff hD, dist_pi_le_iff hD, forall_and]
  simp only [Real.dist_eq]

theorem cast_unit (i j : Fin 7) : (((if i = j then 1 else 0 : ℚ)) : ℝ) = if i = j then 1 else 0 := by
  split <;> simp

theorem inv_left (i j : Fin 7) : |(∑ k, (iv i k : ℝ) * mm k j) - if i = j then 1 else 0| ≤ 1 / 10 ^ 12 := by
  have := cast_abs_le (inverse_table i j).1
  push_cast at this
  rw [cast_unit] at this
  exact this

theorem inv_right (i j : Fin 7) : |(∑ k, (mm i k : ℝ) * iv k j) - if i = j then 1 else 0| ≤ 1 / 10 ^ 12 := by
  have := cast_abs_le (inverse_table i j).2
  push_cast at this
  rw [cast_unit] at this
  exact this

theorem iv_sum (i : Fin 7) (e : Fin 7 → ℝ) (b : ℝ) (h : ∀ k, |e k| ≤ b) :
    |∑ k, (iv i k : ℝ) * e k| ≤ 9 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h 0)
  have hs : ∑ k, |(iv i k : ℝ)| ≤ 9 := by
    have := (Rat.cast_le (K := ℝ)).mpr (inverse_size i)
    push_cast [Rat.cast_abs] at this
    exact this
  refine (sum_abs _ (fun k => |(iv i k : ℝ)| * b) fun k => ?_).trans ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)
  · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hs hb

/-- `∑ₖ aₖ ∑ₙ Mₖₙ dₙ` against `d i`, when `a M` is close to the unit row `i`. -/
theorem near_unit (a : Fin 7 → ℝ) (M : Fin 7 → Fin 7 → ℝ) (d : Fin 7 → ℝ) (i : Fin 7) (δ D : ℝ)
    (h : ∀ j, |(∑ k, a k * M k j) - if i = j then 1 else 0| ≤ δ) (hd : ∀ j, |d j| ≤ D) :
    |∑ k, a k * ∑ n, M k n * d n - d i| ≤ 7 * (δ * D) := by
  have e : ∑ k, a k * ∑ n, M k n * d n - d i =
      ∑ n, ((∑ k, a k * M k n) - if i = n then 1 else 0) * d n := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  refine (sum_abs _ (fun _ => δ * D) fun n => ?_).trans (by simp)
  rw [abs_mul]
  exact mul_le_mul (h n) (hd n) (abs_nonneg _) ((abs_nonneg _).trans (h n))

theorem hh_size (k : Fin 7) : 33 ≤ |(hh k : ℝ)| := by
  have := (Rat.cast_le (K := ℝ)).mpr (curve_table k).2.1
  push_cast [Rat.cast_abs] at this
  exact this

theorem T_lip (v w : X) (D : ℝ) (hv : ∀ i, |v.1 i| ≤ 1 / 10000 ∧ |v.2 i| ≤ 1 / 10000)
    (hw : ∀ i, |w.1 i| ≤ 1 / 10000 ∧ |w.2 i| ≤ 1 / 10000)
    (hD : ∀ i, |v.1 i - w.1 i| ≤ D ∧ |v.2 i - w.2 i| ≤ D) (i : Fin 7) :
    |(T v).1 i - (T w).1 i| ≤ 1 / 2 * D ∧ |(T v).2 i - (T w).2 i| ≤ 1 / 2 * D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  constructor
  · have h1 := fun k => E_lip k v.1 w.1 (v.2 k) (w.2 k) (1 / 10000) D (fun n => (hv n).1) (fun n => (hw n).1)
      (hv k).2 (hw k).2 (fun n => (hD n).1) (hD k).2
    have h2 := iv_sum i _ _ h1
    have h3 := near_unit (fun k => (iv i k : ℝ)) (fun k n => (mm k n : ℝ)) (fun n => v.1 n - w.1 n) i
      (1 / 10 ^ 12) D (inv_left i) (fun n => (hD n).1)
    have e : (T v).1 i - (T w).1 i =
        -(∑ k, (iv i k : ℝ) * (E v.1 (v.2 k) k - E w.1 (w.2 k) k - ∑ n, (mm k n : ℝ) * (v.1 n - w.1 n))) +
        -(∑ k, (iv i k : ℝ) * ∑ n, (mm k n : ℝ) * (v.1 n - w.1 n) - (v.1 i - w.1 i)) := by
      simp only [T, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    refine (add_le_add h2 h3).trans ?_
    nlinarith
  · have h1 := F_lip i v.1 w.1 (v.2 i) (w.2 i) (1 / 10000) D (fun n => (hv n).1) (fun n => (hw n).1)
      (hv i).2 (hw i).2 (fun n => (hD n).1) (hD i).2
    have hh1 := hh_size i
    have hpos : 0 < |(hh i : ℝ)| := by linarith
    have hne : (hh i : ℝ) ≠ 0 := abs_pos.mp hpos
    have e : (T v).2 i - (T w).2 i =
        -((F v.1 (v.2 i) i - F w.1 (w.2 i) i - hh i * (v.2 i - w.2 i)) / hh i) := by
      simp only [T]
      field_simp
      ring
    rw [e, abs_neg, abs_div, div_le_iff₀ hpos]
    refine h1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hh1 hD0]

/-- Zeros of the contact system are the fixed points of `T`. -/
theorem fixed_iff (v : X) : T v = v ↔ (∀ k, E v.1 (v.2 k) k = 0) ∧ ∀ k, F v.1 (v.2 k) k = 0 := by
  constructor
  · intro h
    have h1 : ∀ i, ∑ k, (iv i k : ℝ) * E v.1 (v.2 k) k = 0 := fun i => by
      have : v.1 i - ∑ k, (iv i k : ℝ) * E v.1 (v.2 k) k = v.1 i := congrFun (congrArg Prod.fst h) i
      linarith
    constructor
    · let e : Fin 7 → ℝ := fun k => E v.1 (v.2 k) k
      have h1' : ∀ i, ∑ k, (iv i k : ℝ) * e k = 0 := h1
      have hb : ∀ j, |e j| ≤ ∑ k, |e k| := fun j =>
        Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∀ k, |e k| ≤ 7 * (1 / 10 ^ 12 * ∑ k, |e k|) := fun k => by
        have := near_unit (fun i => (mm k i : ℝ)) (fun i j => (iv i j : ℝ)) e k (1 / 10 ^ 12) _
          (inv_right k) hb
        simp only [h1', mul_zero, Finset.sum_const_zero, zero_sub, abs_neg] at this
        exact this
      have h3 : ∑ k, |e k| ≤ ∑ _k : Fin 7, 7 * (1 / 10 ^ 12 * ∑ k, |e k|) :=
        Finset.sum_le_sum fun k _ => h2 k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : 0 ≤ ∑ k, |e k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      have h5 : ∑ k, |e k| = 0 := by
        push_cast at h3
        linarith
      intro k
      exact abs_eq_zero.mp (le_antisymm ((hb k).trans h5.le) (abs_nonneg _))
    · intro k
      have h2 : v.2 k - F v.1 (v.2 k) k / hh k = v.2 k := congrFun (congrArg Prod.snd h) k
      have hne : (hh k : ℝ) ≠ 0 := abs_pos.mp (by linarith [hh_size k])
      have h3 : F v.1 (v.2 k) k / hh k = 0 := by linarith
      exact (div_eq_zero_iff.mp h3).resolve_right hne
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · funext i; simp [T, h1]
    · funext k; simp [T, h2]

theorem T_zero (i : Fin 7) : |(T 0).1 i| ≤ 1 / 2 * (5 / 10 ^ 11) ∧ |(T 0).2 i| ≤ 1 / 2 * (5 / 10 ^ 11) := by
  have hE : ∀ k, |E 0 0 k| ≤ 2 / 10 ^ 12 := by
    intro k
    have h1 : |(sg k : ℝ) * ∑ n, (ss k n : ℝ) - m0| ≤ 1 / 10 ^ 12 := by
      have := cast_abs_le (value_table k)
      push_cast at this
      exact this
    have h2 := sum_abs (fun n => Real.sin (al k n) - ss k n) (fun _ => 1 / 10 ^ 13) (al_sin k)
    have e : E 0 0 k = (sg k * ∑ n, (ss k n : ℝ) - m0) + sg k * ∑ n, (Real.sin (al k n) - ss k n) := by
      simp only [E, wv, arg_eq]
      simp only [dl, Pi.zero_apply, ite_self, mul_zero, add_zero, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, sg_real, one_mul]
    refine (add_le_add h1 h2).trans ?_
    norm_num
  constructor
  · have h := iv_sum i _ _ hE
    have e : (T 0).1 i = -∑ k, (iv i k : ℝ) * E 0 0 k := by simp [T]
    rw [e, abs_neg]
    exact h.trans (by norm_num)
  · have h1 : |(∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) * cc i n)| ≤ 1 / 10 ^ 11 := by
      have := cast_abs_le (slope_table i)
      push_cast at this
      exact this
    have h2 := sum_abs (fun n : Fin 7 => ((n : ℕ) + 1 : ℝ) * (Real.cos (al i n) - cc i n))
      (fun n => ((n : ℕ) + 1 : ℝ) * (1 / 10 ^ 13)) (fun n => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (al_cos i n) (by positivity))
    have hF : |F 0 0 i| ≤ 2 / 10 ^ 11 := by
      have e : F 0 0 i = (∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) * cc i n) +
          ∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) * (Real.cos (al i n) - cc i n) := by
        simp only [F, sl, arg_eq]
        simp only [dl, Pi.zero_apply, ite_self, mul_zero, add_zero, mul_sub,
          Finset.sum_sub_distrib]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      simp only [Fin.sum_univ_seven]
      norm_num
    have hh1 := hh_size i
    have hpos : 0 < |(hh i : ℝ)| := by linarith
    have e : (T 0).2 i = -(F 0 0 i / hh i) := by simp [T]
    rw [e, abs_neg, abs_div, div_le_iff₀ hpos]
    refine hF.trans ?_
    nlinarith

theorem exists_zero : ∃ v : X, (∀ i, |v.1 i| ≤ 5 / 10 ^ 11 ∧ |v.2 i| ≤ 5 / 10 ^ 11) ∧
    (∀ k, E v.1 (v.2 k) k = 0) ∧ ∀ k, F v.1 (v.2 k) k = 0 := by
  let s : Set X := Metric.closedBall 0 (5 / 10 ^ 11)
  have hmem : ∀ v : X, v ∈ s ↔ ∀ i, |v.1 i| ≤ 5 / 10 ^ 11 ∧ |v.2 i| ≤ 5 / 10 ^ 11 := by
    intro v
    rw [Metric.mem_closedBall, dist_iff _ _ _ (by norm_num)]
    simp
  have hsmall : ∀ v ∈ s, ∀ i, |v.1 i| ≤ 1 / 10000 ∧ |v.2 i| ≤ 1 / 10000 := fun v hv i =>
    ⟨((hmem v).mp hv i).1.trans (by norm_num), ((hmem v).mp hv i).2.trans (by norm_num)⟩
  have h0 : (0 : X) ∈ s := Metric.mem_closedBall_self (by norm_num)
  have hmaps : Set.MapsTo T s s := by
    intro v hv
    rw [hmem]
    intro i
    have h1 := T_lip v 0 (5 / 10 ^ 11) (hsmall v hv) (hsmall 0 h0)
      (fun i => by simpa using (hmem v).mp hv i) i
    have h2 := T_zero i
    constructor
    · have := abs_add_le ((T v).1 i - (T 0).1 i) ((T 0).1 i)
      rw [sub_add_cancel] at this
      linarith [h1.1, h2.1]
    · have := abs_add_le ((T v).2 i - (T 0).2 i) ((T 0).2 i)
      rw [sub_add_cancel] at this
      linarith [h1.2, h2.2]
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    change dist (T v) (T w) ≤ _ * dist v w
    have hd := dist_nonneg (x := v) (y := w)
    rw [dist_iff _ _ _ (by positivity)]
    intro i
    have := T_lip v w (dist v w) (hsmall v hv) (hsmall w hw) ((dist_iff v w _ hd).mp le_rfl) i
    simpa using this
  obtain ⟨v, hv, hf, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps h0
    (edist_ne_top _ _)
  exact ⟨v, (hmem v).mp hv, (fixed_iff v).mp hf⟩

theorem unique_zero (v w : X) (hv : ∀ i, |v.1 i| ≤ 1 / 10000 ∧ |v.2 i| ≤ 1 / 10000)
    (hw : ∀ i, |w.1 i| ≤ 1 / 10000 ∧ |w.2 i| ≤ 1 / 10000)
    (h1 : ∀ k, E v.1 (v.2 k) k = 0) (h2 : ∀ k, F v.1 (v.2 k) k = 0)
    (h3 : ∀ k, E w.1 (w.2 k) k = 0) (h4 : ∀ k, F w.1 (w.2 k) k = 0) : v = w := by
  have hd := dist_nonneg (x := v) (y := w)
  have h := T_lip v w (dist v w) hv hw ((dist_iff v w _ hd).mp le_rfl)
  rw [(fixed_iff v).mpr ⟨h1, h2⟩, (fixed_iff w).mpr ⟨h3, h4⟩] at h
  have h' := (dist_iff v w (1 / 2 * dist v w) (by positivity)).mpr h
  exact dist_le_zero.mp (by linarith)

end Loc

/-! ## E. The contact point is feasible, and it is the only local optimum -/

namespace Loc

/-- `v` solves the contact system and is within `5e-11` of the reference point. -/
def Star (v : X) : Prop := (∀ i, |v.1 i| ≤ 5 / 10 ^ 11 ∧ |v.2 i| ≤ 5 / 10 ^ 11) ∧
  (∀ k, E v.1 (v.2 k) k = 0) ∧ ∀ k, F v.1 (v.2 k) k = 0

theorem sg_cases (k : Fin 7) : (sg k : ℝ) = 1 ∨ (sg k : ℝ) = -1 := by
  have h := sg_real k
  exact (abs_eq zero_le_one).mp h

theorem m0_real : (263 / 100 : ℝ) ≤ m0 ∧ (m0 : ℝ) ≤ 264 / 100 := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr m0_size.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr m0_size.2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- Near a contact the wave stays below the contact height: second-order expansion. -/
theorem contact_window (v : X) (h : Star v) (k : Fin 7) (d : ℝ) (hd : |d| ≤ 7 / 100) :
    |wv (phs v.1) (x0 k + v.2 k + d)| ≤ m0 + v.1 0 := by
  obtain ⟨hs, hE, hF⟩ := h
  let β : Fin 7 → ℝ := fun n => al k n + (((n : ℕ) + 1 : ℝ) * v.2 k + dl v.1 n)
  let t : Fin 7 → ℝ := fun n => Real.sin (β n + ((n : ℕ) + 1 : ℝ) * d) - (Real.sin (β n) +
    ((n : ℕ) + 1 : ℝ) * d * Real.cos (β n) - (((n : ℕ) + 1 : ℝ) * d) ^ 2 / 2 * Real.sin (β n))
  have hd0 := abs_nonneg d
  have ht : ∀ n, |t n| ≤ ((n : ℕ) + 1 : ℝ) ^ 3 / 4 * |d| ^ 3 := by
    intro n
    have hn : ((n : ℕ) : ℝ) + 1 ≤ 7 := by
      have : (n : ℕ) + 1 ≤ 7 := n.isLt
      exact_mod_cast this
    have hn0 : (0 : ℝ) ≤ (n : ℕ) + 1 := by positivity
    have e : |((n : ℕ) + 1 : ℝ) * d| = ((n : ℕ) + 1 : ℝ) * |d| := by rw [abs_mul, abs_of_nonneg hn0]
    have h1 := sin_taylor (β n) (((n : ℕ) + 1 : ℝ) * d) (by rw [e]; nlinarith)
    refine h1.trans (le_of_eq ?_)
    rw [e]; ring
  have hts := sum_abs t _ ht
  have hcub : ∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) ^ 3 / 4 * |d| ^ 3 = 196 * |d| ^ 3 := by
    simp only [Fin.sum_univ_seven]; norm_num; ring
  rw [hcub] at hts
  let c : ℝ := ∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) ^ 2 * Real.sin (β n)
  have hc : |c + hh k| ≤ 1 / 10 ^ 6 := by
    have h1 := cast_abs_le (curve_table k).1
    push_cast at h1
    have h2 := sum_abs (fun n : Fin 7 => ((n : ℕ) + 1 : ℝ) ^ 2 * (Real.sin (β n) - ss k n))
      (fun n => ((n : ℕ) + 1 : ℝ) ^ 2 * (5 / 10 ^ 10)) (fun n => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 := al_sin k n
        have h4 := Real.abs_sin_sub_sin_le (β n) (al k n)
        rw [show β n - al k n = ((n : ℕ) + 1 : ℝ) * v.2 k + dl v.1 n by simp only [β]; ring] at h4
        have h5 := h4.trans (shift_abs n _ _ _ (hs k).2 (dl_abs v.1 _ (fun n => (hs n).1) n))
        have hn : ((n : ℕ) : ℝ) + 2 ≤ 8 := by
          have : (n : ℕ) + 2 ≤ 8 := by omega
          exact_mod_cast this
        have h6 := abs_add_le (Real.sin (β n) - Real.sin (al k n)) (Real.sin (al k n) - ss k n)
        rw [sub_add_sub_cancel] at h6
        linarith)
    have e : c + hh k = ((∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) ^ 2 * ss k n) + hh k) +
        ∑ n : Fin 7, ((n : ℕ) + 1 : ℝ) ^ 2 * (Real.sin (β n) - ss k n) := by
      simp only [c, Fin.sum_univ_seven]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    simp only [Fin.sum_univ_seven]
    norm_num
  have e : wv (phs v.1) (x0 k + v.2 k + d) =
      wv (phs v.1) (x0 k + v.2 k) + d * F v.1 (v.2 k) k - d ^ 2 / 2 * c + ∑ n, t n := by
    have ea : ∀ n : Fin 7, ((n : ℕ) + 1 : ℝ) * (x0 k + v.2 k + d) + phs v.1 n = β n + ((n : ℕ) + 1 : ℝ) * d :=
      fun n => by simp only [β, al, phs]; ring
    simp only [wv, F, sl, ea, arg_eq, c, t]
    simp only [β, Fin.sum_univ_seven]
    ring
  rw [e, hF k]
  have hEk := hE k
  unfold E at hEk
  have hm := m0_real
  have hp := abs_le.mp (hs 0).1
  have hq := (curve_table k).2.2
  have hq1 := (Rat.cast_le (K := ℝ)).mpr hq.1
  have hq2 := (Rat.cast_le (K := ℝ)).mpr hq.2
  push_cast [Rat.cast_abs] at hq1 hq2
  have hq1' := abs_le.mp hq1
  have hc' := abs_le.mp hc
  have ht' := abs_le.mp hts
  have hd2 : |d| ^ 2 = d ^ 2 := sq_abs d
  have hd3 : |d| ^ 3 ≤ 7 / 100 * d ^ 2 := by
    rw [← hd2]; nlinarith [mul_nonneg hd0 hd0]
  have hd4 : d ^ 2 ≤ 49 / 10000 := by rw [← hd2]; nlinarith
  have hd5 := sq_nonneg d
  generalize wv (phs v.1) (x0 k + v.2 k) = w at *
  generalize ∑ n, t n = s at *
  rcases sg_cases k with hg | hg <;> rw [hg] at hEk hq2 <;> rw [abs_le]
  · have hc1 : 33 ≤ c := by linarith
    have hc2 : c ≤ 101 := by linarith
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc1 hd5, mul_le_mul_of_nonneg_left hc2 hd5]
  · have hc1 : c ≤ -33 := by linarith
    have hc2 : -101 ≤ c := by linarith
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc1 hd5, mul_le_mul_of_nonneg_left hc2 hd5]

/-! ### Time grid away from the contacts -/

/-- Reference wave and slope at the time with half-angle tangent `c`. -/
def gv (r : Bool) (c : ℚ) : ℚ := ∑ n : Fin 7, (mode (cs r c) (cs (pr n) (pt n)) (n + 1)).2
def gs (r : Bool) (c : ℚ) : ℚ := ∑ n : Fin 7, ((n : ℕ) + 1 : ℚ) * (mode (cs r c) (cs (pr n) (pt n)) (n + 1)).1

theorem gv_spec (r : Bool) (c : ℚ) : (gv r c : ℝ) = wv ph0 (ang r c) := by
  unfold gv wv
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := (mode_spec r (pr n) c (pt n) (n + 1)).2
  push_cast at h
  exact h

theorem gs_spec (r : Bool) (c : ℚ) : (gs r c : ℝ) = sl ph0 (ang r c) := by
  unfold gs sl
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := (mode_spec r (pr n) c (pt n) (n + 1)).1
  push_cast at h
  rw [h]
  rfl

/-- Cell `[l, u] / 2^16` of the half-angle coordinate: inside the window of contact `k < 7`, or a grid cell. -/
def cell (r : Bool) (l u : ℤ) (k : ℕ) : Bool :=
  if h : k < 7 then
    decide (zr ⟨k, h⟩ = r ∧ |(l : ℚ) / 65536 - zt ⟨k, h⟩| ≤ 349 / 10000 ∧ |(u : ℚ) / 65536 - zt ⟨k, h⟩| ≤ 349 / 10000)
  else
    let c : ℚ := (l + u : ℤ) / 131072
    let d : ℚ := (u - l : ℤ) / 65536
    decide (0 ≤ d ∧ 7 * d ≤ 1 ∧ |gv r c| + |gs r c| * d + 70 * d ^ 2 + 196 * d ^ 3 ≤ m0 - 1 / 10 ^ 6)

def cells (r : Bool) : ℤ → List (ℤ × ℕ) → Bool
  | l, [] => decide (65536 < l)
  | l, (u, k) :: rest => cell r l u k && cells r u rest

theorem phase_shift (p : Fin 7 → ℝ) (r x : ℝ) (h : ∀ n, |p n| ≤ r) :
    |wv (phs p) x - wv ph0 x| ≤ 7 * r := by
  have e : wv (phs p) x - wv ph0 x = ∑ n : Fin 7, (Real.sin (((n : ℕ) + 1 : ℝ) * x + phs p n) -
      Real.sin (((n : ℕ) + 1 : ℝ) * x + ph0 n)) := by simp only [wv, Finset.sum_sub_distrib]
  rw [e]
  refine (sum_abs _ (fun _ => r) fun n => ?_).trans (by simp)
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [show ((n : ℕ) + 1 : ℝ) * x + phs p n - (((n : ℕ) + 1 : ℝ) * x + ph0 n) = dl p n by unfold phs; ring]
  exact dl_abs p r h n

theorem grid_step (x d h : ℝ) (hd : |d| ≤ h) (hh : 7 * h ≤ 1) :
    |wv ph0 (x + d)| ≤ |wv ph0 x| + |sl ph0 x| * h + 70 * h ^ 2 + 196 * h ^ 3 := by
  have h0 := (abs_nonneg d).trans hd
  let t : Fin 7 → ℝ := fun n => Real.sin (((n : ℕ) + 1 : ℝ) * (x + d) + ph0 n) -
    (Real.sin (((n : ℕ) + 1 : ℝ) * x + ph0 n) + ((n : ℕ) + 1 : ℝ) * d * Real.cos (((n : ℕ) + 1 : ℝ) * x + ph0 n))
  have ht : ∀ n, |t n| ≤ ((n : ℕ) + 1 : ℝ) ^ 2 / 2 * h ^ 2 + ((n : ℕ) + 1 : ℝ) ^ 3 / 4 * h ^ 3 := by
    intro n
    have hn : ((n : ℕ) : ℝ) + 1 ≤ 7 := by
      have : (n : ℕ) + 1 ≤ 7 := n.isLt
      exact_mod_cast this
    have hn0 : (0 : ℝ) ≤ (n : ℕ) + 1 := by positivity
    have e : |((n : ℕ) + 1 : ℝ) * d| = ((n : ℕ) + 1 : ℝ) * |d| := by rw [abs_mul, abs_of_nonneg hn0]
    have hb : ((n : ℕ) + 1 : ℝ) * |d| ≤ ((n : ℕ) + 1 : ℝ) * h := mul_le_mul_of_nonneg_left hd hn0
    set α := ((n : ℕ) + 1 : ℝ) * x + ph0 n
    have h1 := sin_taylor α (((n : ℕ) + 1 : ℝ) * d) (by rw [e]; nlinarith)
    have h2 : |(((n : ℕ) + 1 : ℝ) * d) ^ 2 / 2 * Real.sin α| ≤ (((n : ℕ) + 1 : ℝ) * h) ^ 2 / 2 := by
      rw [abs_mul, abs_div, abs_pow, e, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one α)).trans ?_
      have := pow_le_pow_left₀ (by positivity) hb 2
      linarith
    have h3 : |((n : ℕ) + 1 : ℝ) * d| ^ 3 ≤ (((n : ℕ) + 1 : ℝ) * h) ^ 3 := by
      rw [e]; exact pow_le_pow_left₀ (by positivity) hb 3
    have ee : t n = (Real.sin (α + ((n : ℕ) + 1 : ℝ) * d) - (Real.sin α + ((n : ℕ) + 1 : ℝ) * d * Real.cos α -
        (((n : ℕ) + 1 : ℝ) * d) ^ 2 / 2 * Real.sin α)) + -((((n : ℕ) + 1 : ℝ) * d) ^ 2 / 2 * Real.sin α) := by
      simp only [t]
      rw [show ((n : ℕ) + 1 : ℝ) * (x + d) + ph0 n = α + ((n : ℕ) + 1 : ℝ) * d by simp only [α]; ring]
      ring
    rw [ee]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    nlinarith
  have hs := sum_abs t _ ht
  have e : wv ph0 (x + d) = wv ph0 x + (d * sl ph0 x + ∑ n, t n) := by
    simp only [wv, sl, t, Fin.sum_univ_seven]; ring
  have hq : ∑ n : Fin 7, (((n : ℕ) + 1 : ℝ) ^ 2 / 2 * h ^ 2 + ((n : ℕ) + 1 : ℝ) ^ 3 / 4 * h ^ 3) =
      70 * h ^ 2 + 196 * h ^ 3 := by
    simp only [Fin.sum_univ_seven]; norm_num; ring
  rw [hq] at hs
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 := abs_add_le (d * sl ph0 x) (∑ n, t n)
  rw [abs_mul] at h4
  nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg (sl ph0 x))]

theorem cell_sound (v : X) (hv : Star v) (r : Bool) (l u : ℤ) (k : ℕ) (hc : cell r l u k = true) (z : ℝ)
    (hl : (l : ℝ) / 65536 ≤ z) (hu : z ≤ (u : ℝ) / 65536) :
    |wv (phs v.1) (ang r z)| ≤ m0 + v.1 0 := by
  unfold cell at hc
  split at hc
  · rename_i hk
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hc
    have h2' := cast_abs_le h2
    have h3' := cast_abs_le h3
    push_cast at h2' h3'
    set j : Fin 7 := ⟨k, hk⟩
    have hz : |z - zt j| ≤ 349 / 10000 := by
      rw [abs_le] at *
      constructor <;> linarith [h2'.1, h2'.2, h3'.1, h3'.2]
    have h4 := ang_lip r (zt j) z
    have h5 := (hv.1 j).2
    have e : ang r z = x0 j + v.2 j + (ang r z - ang r (zt j) - v.2 j) := by
      unfold x0; rw [h1]; ring
    rw [e]
    refine contact_window v hv j _ ((abs_sub _ _).trans ?_)
    linarith
  · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hc
    set c : ℚ := ((l + u : ℤ) : ℚ) / 131072
    set d : ℚ := ((u - l : ℤ) : ℚ) / 65536
    have hcr : (c : ℝ) = (l + u) / 131072 := by simp only [c]; push_cast; rfl
    have hdr : (d : ℝ) = (u - l) / 65536 := by simp only [d]; push_cast; rfl
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast [Rat.cast_abs] at h2' h3'
    rw [gv_spec, gs_spec] at h3'
    have hz : |ang r z - ang r c| ≤ d := by
      refine (ang_lip r c z).trans ?_
      have : |z - c| ≤ d / 2 := by rw [hcr, hdr, abs_le]; constructor <;> linarith
      linarith
    have h4 := grid_step (ang r c) _ _ hz h2'
    rw [add_sub_cancel] at h4
    have h5 := phase_shift v.1 _ (ang r z) (fun n => (hv.1 n).1)
    have h6 := abs_add_le (wv (phs v.1) (ang r z) - wv ph0 (ang r z)) (wv ph0 (ang r z))
    rw [sub_add_cancel] at h6
    have h7 := (abs_le.mp (hv.1 0).1).1
    linarith

theorem cells_sound (v : X) (hv : Star v) (r : Bool) (cs : List (ℤ × ℕ)) (l : ℤ) (hc : cells r l cs = true) (z : ℝ)
    (hl : (l : ℝ) / 65536 ≤ z) (hu : z ≤ 1) : |wv (phs v.1) (ang r z)| ≤ m0 + v.1 0 := by
  induction cs generalizing l with
  | nil =>
    have h := of_decide_eq_true hc
    have h' : (65536 : ℝ) < l := by exact_mod_cast h
    rw [div_le_iff₀ (by norm_num)] at hl
    linarith
  | cons a rest ih =>
    obtain ⟨u, k⟩ := a
    simp only [cells, Bool.and_eq_true] at hc
    rcases le_total z ((u : ℝ) / 65536) with h | h
    · exact cell_sound v hv r l u k hc.1 z hl h
    · exact ih u hc.2 h

end Loc

namespace Loc

def gridA : List (ℤ × ℕ) := [
  (-63502, 7), (-60748, 7), (-56991, 7), (-51849, 7), (-45049, 7), (-39745, 7), (-36347, 7), (-34295, 7),
  (-33713, 7), (-29192, 5), (-27456, 7), (-24326, 7), (-18359, 7), (-14007, 7), (-12598, 7), (-8077, 6),
  (-5337, 7), (1096, 7), (4540, 7), (6589, 7), (8641, 7), (11723, 7), (18312, 7), (22091, 7), (24060, 7),
  (24071, 7), (28592, 0), (30471, 7), (33821, 7), (39489, 7), (46003, 7), (50288, 7), (53062, 7), (54882, 7),
  (56089, 7), (56291, 7), (60812, 1), (61858, 7), (63366, 7), (65522, 7), (68576, 7)]
theorem gridA_ok : cells false (-65536) gridA = true := by decide +kernel

def gridB : List (ℤ × ℕ) := [
  (-64027, 7), (-62915, 7), (-62250, 7), (-57729, 4), (-56814, 7), (-55520, 7), (-53679, 7), (-51037, 7),
  (-47196, 7), (-41528, 7), (-33208, 7), (-26707, 7), (-22500, 7), (-20021, 7), (-19225, 7), (-14704, 3),
  (-12746, 7), (-9056, 7), (-1813, 7), (1389, 7), (1789, 7), (6310, 2), (8991, 7), (14984, 7), (19892, 7),
  (24852, 7), (30387, 7), (36173, 7), (40083, 7), (44339, 7), (48543, 7), (54668, 7), (60279, 7), (64027, 7),
  (66633, 7)]
theorem gridB_ok : cells true (-65536) gridB = true := by decide +kernel

end Loc

/-! ## F. Peak at the contact point, local optimality, and the reduction of the far field -/

namespace Loc

theorem wv_congr (ph : Fin 7 → ℝ) (x y : ℝ) (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    wv ph x = wv ph y := by
  unfold wv
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := harmonic_trig x (n + 1)
  have h2 := harmonic_trig y (n + 1)
  rw [hc, hs, h2] at h1
  have h3 := congrArg Prod.fst h1
  have h4 := congrArg Prod.snd h1
  push_cast at h3 h4
  rw [Real.sin_add, Real.sin_add, h3, h4]

/-- Half-angle coordinates of a point of the unit circle. -/
theorem exists_half (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ r t, (-1 ≤ t ∧ t ≤ 1) ∧ Cover.cosOf r t = c ∧ chartSin t = s ∧ (0 ≤ c → r = false) ∧ (0 ≤ s → 0 ≤ t) := by
  have hs : |s| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c]) zero_le_one
  have key : ∀ c' : ℝ, 0 ≤ c' → c' ^ 2 + s ^ 2 = 1 →
      (-1 ≤ s / (1 + c') ∧ s / (1 + c') ≤ 1) ∧ chartCos (s / (1 + c')) = c' ∧ chartSin (s / (1 + c')) = s ∧
        (0 ≤ s → 0 ≤ s / (1 + c')) := by
    intro c' hc' h'
    have hd : 0 < 1 + c' := by linarith
    obtain ⟨h1, h2⟩ := chart_inverse c' s h' (by linarith)
    refine ⟨?_, h1, h2, fun h0 => div_nonneg h0 hd.le⟩
    rw [← abs_le, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    linarith
  by_cases hc : 0 ≤ c
  · obtain ⟨h1, h2, h3, h4⟩ := key c hc h
    exact ⟨false, _, h1, by simpa [Cover.cosOf] using h2, h3, fun _ => rfl, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := key (-c) (by linarith) (by simpa only [neg_sq] using h)
    exact ⟨true, _, h1, by simp [Cover.cosOf, h2], h3, fun h0 => absurd h0 hc, h4⟩

/-- The wave at the contact point never exceeds the contact height. -/
theorem star_peak (v : X) (hv : Star v) (x : ℝ) : |wv (phs v.1) x| ≤ m0 + v.1 0 := by
  obtain ⟨r, t, ht, hc, hs, -, -⟩ := exists_half _ _ (cos_sin_circle x)
  rw [wv_congr (phs v.1) x (ang r t) (by rw [cos_ang, hc]) (by rw [sin_ang, hs])]
  have hl : (((-65536 : ℤ)) : ℝ) / 65536 ≤ t := by push_cast; linarith [ht.1]
  cases r
  · exact cells_sound v hv false gridA _ gridA_ok t hl ht.2
  · exact cells_sound v hv true gridB _ gridB_ok t hl ht.2

theorem local_opt (v : X) (hv : Star v) (δ : Fin 7 → ℝ) (hδ : ∀ n, |δ n| ≤ 10005 / 10000000)
    (hf : ∀ x, |wv (phs δ) x| ≤ m0 + v.1 0) (n : Fin 7) (hn : n ≠ 0) : δ n = v.1 n := by
  obtain ⟨hs, hE, -⟩ := hv
  let d : Fin 7 → ℝ := fun n => dl δ n - dl v.1 n
  have hd0 : d 0 = 0 := by simp [d, dl]
  let S : ℝ := ∑ n, |d n|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let w : Fin 7 → ℝ := fun k => ∑ n, (mm k n : ℝ) * d n
  have hw : ∀ k, w k ≤ 1001 / 1000000 * S := by
    intro k
    have h1 := hf (x0 k + v.2 k)
    have h2 := hE k
    unfold E at h2
    let t : Fin 7 → ℝ := fun n =>
      Real.sin (al k n + (((n : ℕ) + 1 : ℝ) * v.2 k + dl δ n)) -
        Real.sin (al k n + (((n : ℕ) + 1 : ℝ) * v.2 k + dl v.1 n)) - cc k n * d n
    have ht : ∀ n, |t n| ≤ 1001 / 1000000 * |d n| := by
      intro n
      have hn7 : ((n : ℕ) : ℝ) + 1 ≤ 7 := by
        have : (n : ℕ) + 1 ≤ 7 := n.isLt
        exact_mod_cast this
      have hy : |((n : ℕ) + 1 : ℝ) * v.2 k| ≤ 7 * (5 / 10 ^ 11) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hn7 (hs k).2 (abs_nonneg _) (by norm_num)
      have b1 : |((n : ℕ) + 1 : ℝ) * v.2 k + dl δ n| ≤ 10006 / 10000000 := by
        refine (abs_add_le _ _).trans ?_
        linarith [dl_abs δ _ hδ n]
      have b2 : |((n : ℕ) + 1 : ℝ) * v.2 k + dl v.1 n| ≤ 10006 / 10000000 := by
        refine (abs_add_le _ _).trans ?_
        linarith [dl_abs v.1 _ (fun n => (hs n).1) n]
      have h3 := sin_lin (al k n) _ _ _ b1 b2
      rw [add_sub_add_left_eq_sub] at h3
      change |_ - d n * Real.cos (al k n)| ≤ _ * |d n| at h3
      have h4 : |d n * (Real.cos (al k n) - cc k n)| ≤ |d n| * (1 / 10 ^ 13) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (al_cos k n) (abs_nonneg _)
      have e : t n = (Real.sin (al k n + (((n : ℕ) + 1 : ℝ) * v.2 k + dl δ n)) -
          Real.sin (al k n + (((n : ℕ) + 1 : ℝ) * v.2 k + dl v.1 n)) - d n * Real.cos (al k n)) +
          d n * (Real.cos (al k n) - cc k n) := by simp only [t]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := abs_nonneg (d n)
      linarith
    have hts := sum_abs t _ ht
    rw [← Finset.mul_sum] at hts
    change |∑ n, t n| ≤ 1001 / 1000000 * S at hts
    have e : w k = sg k * (wv (phs δ) (x0 k + v.2 k) - wv (phs v.1) (x0 k + v.2 k)) - sg k * ∑ n, t n := by
      simp only [w, wv, arg_eq, t, Fin.sum_univ_seven, mm, hd0]
      norm_num
      ring
    have h5 : -(sg k * ∑ n, t n) ≤ |∑ n, t n| := by
      have := neg_abs_le (sg k * ∑ n, t n)
      rw [abs_mul, sg_real, one_mul] at this
      linarith
    have h6 : sg k * wv (phs δ) (x0 k + v.2 k) ≤ m0 + v.1 0 := by
      have := le_abs_self (sg k * wv (phs δ) (x0 k + v.2 k))
      rw [abs_mul, sg_real, one_mul] at this
      exact this.trans h1
    rw [e, mul_sub]
    linarith
  have hrow : ∀ i, |d i| ≤ (ww i * (1001 / 1000000) + 1 / 10 ^ 10) * S := by
    intro i
    have hwi : (0 : ℝ) ≤ ww i := by exact_mod_cast ww_nonneg i
    by_cases hi : i = 0
    · rw [hi, hd0, abs_zero]
      have : (0 : ℝ) ≤ ww 0 := by exact_mod_cast ww_nonneg 0
      positivity
    have cert : ∀ (P : Fin 7 → ℚ) (s : ℝ), (∀ k, 0 ≤ P k) → ∑ k, P k ≤ ww i →
        (∀ n, n ≠ 0 → |(∑ k, (P k : ℝ) * mm k n) - s * if i = n then 1 else 0| ≤ 1 / 10 ^ 10) →
        s * d i ≤ (ww i * (1001 / 1000000) + 1 / 10 ^ 10) * S := by
      intro P s hP hsum hrow
      have hsum' : ∑ k, (P k : ℝ) ≤ ww i := by exact_mod_cast hsum
      have a1 : ∑ k, (P k : ℝ) * w k ≤ ww i * (1001 / 1000000 * S) := by
        calc ∑ k, (P k : ℝ) * w k ≤ ∑ k, (P k : ℝ) * (1001 / 1000000 * S) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hw k) (by exact_mod_cast hP k)
          _ = (∑ k, (P k : ℝ)) * (1001 / 1000000 * S) := by rw [Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hsum' (by positivity)
      have a2 : s * d i - ∑ k, (P k : ℝ) * w k =
          ∑ n, -(((∑ k, (P k : ℝ) * mm k n) - s * if i = n then 1 else 0) * d n) := by
        simp only [w, sub_mul, neg_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_ite,
          mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
      have a3 : |∑ n, -(((∑ k, (P k : ℝ) * mm k n) - s * if i = n then 1 else 0) * d n)| ≤ 1 / 10 ^ 10 * S := by
        refine (sum_abs _ (fun n => 1 / 10 ^ 10 * |d n|) fun n => ?_).trans (by rw [← Finset.mul_sum])
        rw [abs_neg, abs_mul]
        by_cases hn : n = 0
        · rw [hn, hd0]; simp
        · exact mul_le_mul_of_nonneg_right (hrow n hn) (abs_nonneg _)
      rw [← a2] at a3
      linarith [(abs_le.mp a3).2]
    rw [abs_le]
    constructor
    · have := cert (pm i) (-1) (fun k => (cert_nonneg i k).2) (cert_size i hi).2 (fun n hn => by
        have h := cast_abs_le (cert_table i hi n hn).2
        push_cast at h
        rw [cast_unit] at h
        rw [neg_one_mul, sub_neg_eq_add]
        exact h)
      linarith
    · have := cert (pp i) 1 (fun k => (cert_nonneg i k).1) (cert_size i hi).1 (fun n hn => by
        have h := cast_abs_le (cert_table i hi n hn).1
        push_cast at h
        rw [cast_unit] at h
        rw [one_mul]
        exact h)
      linarith
  have htot : S ≤ ∑ i, (ww i * (1001 / 1000000) + 1 / 10 ^ 10 : ℝ) * S := Finset.sum_le_sum fun i _ => hrow i
  have hct : (∑ i, (ww i : ℝ)) * (1001 / 1000000) ≤ 9 / 10 := by
    have := (Rat.cast_le (K := ℝ)).mpr cert_total
    push_cast at this
    exact this
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htot
  have hS0 : S = 0 := by
    push_cast at htot
    nlinarith
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (d i))).mp hS0 n (Finset.mem_univ n)
  have h' : dl δ n - dl v.1 n = 0 := abs_eq_zero.mp h
  simp only [dl, hn, ite_false] at h'
  linarith

theorem near_ang (r : Bool) (lo hi : ℤ) (t : ℝ) (q : ℚ) (h : Cover.Near lo hi t)
    (h1 : q - 50025 / 100000000 ≤ lo / 16777216) (h2 : hi / 16777216 ≤ q + 50025 / 100000000) :
    |ang r t - ang r q| ≤ 10005 / 10000000 := by
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  refine (ang_lip r q t).trans ?_
  have : |t - q| ≤ 50025 / 100000000 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  linarith

/-- Far field in angles: in the sector `cos a ≥ 0`, `sin a ≥ 0`, a peak of at most `tau` forces every relative
phase to be within `0.0010005` of the reference phase. -/
theorem far_field (a b c d e f : ℝ) (hc : 0 ≤ Real.cos a) (hs : 0 ≤ Real.sin a)
    (h : ∀ x, |wave a b c d e f x| ≤ Cover.tau) :
    ∃ δ : Fin 7 → ℝ, (∀ n, |δ n| ≤ 10005 / 10000000) ∧
      (Real.cos a = Real.cos (phs δ 1) ∧ Real.sin a = Real.sin (phs δ 1)) ∧
      (Real.cos b = Real.cos (phs δ 2) ∧ Real.sin b = Real.sin (phs δ 2)) ∧
      (Real.cos c = Real.cos (phs δ 3) ∧ Real.sin c = Real.sin (phs δ 3)) ∧
      (Real.cos d = Real.cos (phs δ 4) ∧ Real.sin d = Real.sin (phs δ 4)) ∧
      (Real.cos e = Real.cos (phs δ 5) ∧ Real.sin e = Real.sin (phs δ 5)) ∧
      (Real.cos f = Real.cos (phs δ 6) ∧ Real.sin f = Real.sin (phs δ 6)) := by
  obtain ⟨r1, t1, i1, c1, s1, k1, k1'⟩ := exists_half _ _ (cos_sin_circle a)
  obtain ⟨r2, t2, i2, c2, s2, -, -⟩ := exists_half _ _ (cos_sin_circle b)
  obtain ⟨r3, t3, i3, c3, s3, -, -⟩ := exists_half _ _ (cos_sin_circle c)
  obtain ⟨r4, t4, i4, c4, s4, -, -⟩ := exists_half _ _ (cos_sin_circle d)
  obtain ⟨r5, t5, i5, c5, s5, -, -⟩ := exists_half _ _ (cos_sin_circle e)
  obtain ⟨r6, t6, i6, c6, s6, -, -⟩ := exists_half _ _ (cos_sin_circle f)
  have hr1 := k1 hc
  subst hr1
  have hb : Cover.start.Has t1 t2 t3 t4 t5 t6 := by
    simp only [Cover.Box.Has, Cover.Arc.Has, Cover.start]
    norm_num
    exact ⟨⟨k1' hs, i1.2⟩, i2, i3, i4, i5, i6⟩
  obtain ⟨hg, n1, n2, n3, n4, n5, n6⟩ := Cover.covered_start ⟨r2, r3, r4, r5, r6⟩ t1 t2 t3 t4 t5 t6 a b c d e f hb
    ⟨⟨by rw [← c1]; rfl, s1.symm⟩, ⟨c2.symm, s2.symm⟩, ⟨c3.symm, s3.symm⟩, ⟨c4.symm, s4.symm⟩,
      ⟨c5.symm, s5.symm⟩, ⟨c6.symm, s6.symm⟩⟩ h
  simp only [Cover.starSigns, Cover.Signs.mk.injEq] at hg
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hg
  let δ : Fin 7 → ℝ := ![0, ang false t1 - ang false (pt 1), ang true t2 - ang true (pt 2),
    ang true t3 - ang true (pt 3), ang true t4 - ang true (pt 4), ang true t5 - ang true (pt 5),
    ang true t6 - ang true (pt 6)]
  have e1 : phs δ 1 = ang false t1 := by simp [phs, ph0, dl, δ, pr]
  have e2 : phs δ 2 = ang true t2 := by simp [phs, ph0, dl, δ, pr]
  have e3 : phs δ 3 = ang true t3 := by simp [phs, ph0, dl, δ, pr]
  have e4 : phs δ 4 = ang true t4 := by simp [phs, ph0, dl, δ, pr]
  have e5 : phs δ 5 = ang true t5 := by simp [phs, ph0, dl, δ, pr]
  have e6 : phs δ 6 = ang true t6 := by simp [phs, ph0, dl, δ, pr]
  refine ⟨δ, ?_, ?_⟩
  · have hz : |δ 0| ≤ 10005 / 10000000 := by simp only [δ, Matrix.cons_val_zero, abs_zero]; norm_num
    have g1 : |δ 1| ≤ 10005 / 10000000 := near_ang _ _ _ _ _ n1 (by decide +kernel) (by decide +kernel)
    have g2 : |δ 2| ≤ 10005 / 10000000 := near_ang _ _ _ _ _ n2 (by decide +kernel) (by decide +kernel)
    have g3 : |δ 3| ≤ 10005 / 10000000 := near_ang _ _ _ _ _ n3 (by decide +kernel) (by decide +kernel)
    have g4 : |δ 4| ≤ 10005 / 10000000 := near_ang _ _ _ _ _ n4 (by decide +kernel) (by decide +kernel)
    have g5 : |δ 5| ≤ 10005 / 10000000 := near_ang _ _ _ _ _ n5 (by decide +kernel) (by decide +kernel)
    have g6 : |δ 6| ≤ 10005 / 10000000 := near_ang _ _ _ _ _ n6 (by decide +kernel) (by decide +kernel)
    intro n
    fin_cases n
    exacts [hz, g1, g2, g3, g4, g5, g6]
  · rw [e1, e2, e3, e4, e5, e6]
    simp only [cos_ang, sin_ang]
    exact ⟨⟨c1.symm, s1.symm⟩, ⟨c2.symm, s2.symm⟩, ⟨c3.symm, s3.symm⟩, ⟨c4.symm, s4.symm⟩, ⟨c5.symm, s5.symm⟩,
      ⟨c6.symm, s6.symm⟩⟩

end Loc

/-! ## G. The polynomial contact system and the main theorem

The orbit, sector and optimality arguments follow `CFM.Six` (see part A for attribution). -/

/-- Coordinate order: `c₂, s₂, c₃, s₃, c₄, s₄, c₅, s₅, c₆, s₆, c₇, s₇`, contacts `z₁, z₂, w₃, w₄, w₅, z₆, z₇`, `m`.
Contacts `z` are in the primary chart `x = 2 arctan z`, contacts `w` in the reciprocal chart `x = π - 2 arctan w`. -/
abbrev Vec := Fin 20 → ℝ

/-- Decimal center of the isolating boxes. -/
def center : Fin 20 → ℚ :=
  ![0.9558202647610, 0.2939517332360, -0.9990698967020, -0.04312008236200, -0.6404569458510, -0.7679940758310,
    -0.6095106208380, 0.7927779027480, -0.3730583968490, -0.9278078640220, -0.9943952262100, -0.1057266952610,
    0.4017909097110, 0.8934319495990, 0.06179653440300, -0.2588557605480, -0.9153614648580, -0.4799261001050,
    -0.1577318842200, 2.639405227348]

/-- The open box that isolates one zero of the contact system. -/
def InBox (q : Vec) : Prop := ∀ i, (center i : ℝ) - 3 / 100000 < q i ∧ q i < center i + 3 / 100000

/-- A much smaller box, which certifies about ten decimals of every coordinate. -/
def TightBox (q : Vec) : Prop := ∀ i, |q i - center i| ≤ 1 / 10 ^ 10

noncomputable def contactValue (q : Vec) (z : ℝ) : ℝ :=
  Q (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) z

noncomputable def contactValueReciprocal (q : Vec) (w : ℝ) : ℝ :=
  Qr (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) w

noncomputable def contactSlope (q : Vec) (z : ℝ) : ℝ :=
  R (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) z

noncomputable def contactSlopeReciprocal (q : Vec) (w : ℝ) : ℝ :=
  Rr (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) w

/-- Six circle equations, then the signed height and stationarity equations of the seven contacts. -/
noncomputable def equations (q : Vec) : Vec :=
  ![q 0 ^ 2 + q 1 ^ 2 - 1,
    q 2 ^ 2 + q 3 ^ 2 - 1,
    q 4 ^ 2 + q 5 ^ 2 - 1,
    q 6 ^ 2 + q 7 ^ 2 - 1,
    q 8 ^ 2 + q 9 ^ 2 - 1,
    q 10 ^ 2 + q 11 ^ 2 - 1,
    contactValue q (q 12) - q 19 * D (q 12) ^ 7, contactSlope q (q 12),
    contactValue q (q 13) - q 19 * D (q 13) ^ 7, contactSlope q (q 13),
    contactValueReciprocal q (q 14) + q 19 * D (q 14) ^ 7, contactSlopeReciprocal q (q 14),
    contactValueReciprocal q (q 15) - q 19 * D (q 15) ^ 7, contactSlopeReciprocal q (q 15),
    contactValueReciprocal q (q 16) + q 19 * D (q 16) ^ 7, contactSlopeReciprocal q (q 16),
    contactValue q (q 17) + q 19 * D (q 17) ^ 7, contactSlope q (q 17),
    contactValue q (q 18) - q 19 * D (q 18) ^ 7, contactSlope q (q 18)]

/-- The relative phases of a minimizer, up to two symmetries that keep the peak.  `ε = -1` reverses the sign of the
signal (all phases shifted by `π`), which turns every even relative phase by `π`.  `η = -1` reverses time and sign
(all phases negated), which negates every relative phase. -/
def Orbit (q : Vec) (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ : ℝ) : Prop :=
  ∃ ε η : ℝ, (ε = -1 ∨ ε = 1) ∧ (η = -1 ∨ η = 1) ∧
    c₂ = ε * q 0 ∧ s₂ = ε * η * q 1 ∧ c₃ = q 2 ∧ s₃ = η * q 3 ∧
    c₄ = ε * q 4 ∧ s₄ = ε * η * q 5 ∧ c₅ = q 6 ∧ s₅ = η * q 7 ∧
    c₆ = ε * q 8 ∧ s₆ = ε * η * q 9 ∧ c₇ = q 10 ∧ s₇ = η * q 11

namespace Loc

/-- The contact coordinates of the unknowns `v` with contact half-angles `z`. -/
noncomputable def mk (v : X) (z : Fin 7 → ℝ) : Vec :=
  ![Real.cos (phs v.1 1), Real.sin (phs v.1 1), Real.cos (phs v.1 2), Real.sin (phs v.1 2),
    Real.cos (phs v.1 3), Real.sin (phs v.1 3), Real.cos (phs v.1 4), Real.sin (phs v.1 4),
    Real.cos (phs v.1 5), Real.sin (phs v.1 5), Real.cos (phs v.1 6), Real.sin (phs v.1 6),
    z 0, z 1, z 2, z 3, z 4, z 5, z 6, m0 + v.1 0]

theorem primary (v : X) (z : ℝ) (zz : Fin 7 → ℝ) (k : Fin 7) (hr : zr k = false)
    (h : ang (zr k) z = x0 k + v.2 k) :
    contactValue (mk v zz) z = D z ^ 7 * wv (phs v.1) (x0 k + v.2 k) ∧
      contactSlope (mk v zz) z = D z ^ 7 * F v.1 (v.2 k) k := by
  have hc : Real.cos (x0 k + v.2 k) = chartCos z := by rw [← h, cos_ang, hr]; rfl
  have hs : Real.sin (x0 k + v.2 k) = chartSin z := by rw [← h, sin_ang]
  rw [F, wv_eq _ (phs_zero _), sl_eq _ (phs_zero _)]
  exact ⟨wave_chart _ _ _ _ _ _ _ z hc hs, slope_chart _ _ _ _ _ _ _ z hc hs⟩

theorem reciprocal (v : X) (z : ℝ) (zz : Fin 7 → ℝ) (k : Fin 7) (hr : zr k = true)
    (h : ang (zr k) z = x0 k + v.2 k) :
    contactValueReciprocal (mk v zz) z = D z ^ 7 * wv (phs v.1) (x0 k + v.2 k) ∧
      contactSlopeReciprocal (mk v zz) z = D z ^ 7 * F v.1 (v.2 k) k := by
  have hc : Real.cos (x0 k + v.2 k) = -chartCos z := by rw [← h, cos_ang, hr]; rfl
  have hs : Real.sin (x0 k + v.2 k) = chartSin z := by rw [← h, sin_ang]
  rw [F, wv_eq _ (phs_zero _), sl_eq _ (phs_zero _)]
  exact ⟨wave_chart_reciprocal _ _ _ _ _ _ _ z hc hs, slope_chart_reciprocal _ _ _ _ _ _ _ z hc hs⟩

theorem height_iff (z w M s : ℝ) (hs : s = 1 ∨ s = -1) (N : ℝ) (hN : N = D z ^ 7 * w) :
    N - s * (M * D z ^ 7) = 0 ↔ s * w - M = 0 := by
  have hd := (pow_pos (D_pos z) 7).ne'
  have e : N - s * (M * D z ^ 7) = D z ^ 7 * (w - s * M) := by rw [hN]; ring
  rw [e, mul_eq_zero, or_iff_right hd]
  rcases hs with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem scaled_iff (z w N : ℝ) (hN : N = D z ^ 7 * w) : N = 0 ↔ w = 0 := by
  rw [hN, mul_eq_zero, or_iff_right (pow_pos (D_pos z) 7).ne']

theorem equations_iff (v : X) (z : Fin 7 → ℝ) (hz : ∀ k, ang (zr k) (z k) = x0 k + v.2 k) :
    equations (mk v z) = 0 ↔ (∀ k, E v.1 (v.2 k) k = 0) ∧ ∀ k, F v.1 (v.2 k) k = 0 := by
  have a0 := primary v (z 0) z 0 rfl (hz 0)
  have a1 := primary v (z 1) z 1 rfl (hz 1)
  have a2 := reciprocal v (z 2) z 2 rfl (hz 2)
  have a3 := reciprocal v (z 3) z 3 rfl (hz 3)
  have a4 := reciprocal v (z 4) z 4 rfl (hz 4)
  have a5 := primary v (z 5) z 5 rfl (hz 5)
  have a6 := primary v (z 6) z 6 rfl (hz 6)
  have g0 : (sg 0 : ℝ) = 1 := by norm_num [sg]
  have g1 : (sg 1 : ℝ) = 1 := by norm_num [sg]
  have g2 : (sg 2 : ℝ) = -1 := by norm_num [sg]
  have g3 : (sg 3 : ℝ) = 1 := by norm_num [sg]
  have g4 : (sg 4 : ℝ) = -1 := by norm_num [sg]
  have g5 : (sg 5 : ℝ) = -1 := by norm_num [sg]
  have g6 : (sg 6 : ℝ) = 1 := by norm_num [sg]
  have h0 := height_iff (z 0) _ (m0 + v.1 0) _ (sg_cases 0) _ a0.1
  have h1 := height_iff (z 1) _ (m0 + v.1 0) _ (sg_cases 1) _ a1.1
  have h2 := height_iff (z 2) _ (m0 + v.1 0) _ (sg_cases 2) _ a2.1
  have h3 := height_iff (z 3) _ (m0 + v.1 0) _ (sg_cases 3) _ a3.1
  have h4 := height_iff (z 4) _ (m0 + v.1 0) _ (sg_cases 4) _ a4.1
  have h5 := height_iff (z 5) _ (m0 + v.1 0) _ (sg_cases 5) _ a5.1
  have h6 := height_iff (z 6) _ (m0 + v.1 0) _ (sg_cases 6) _ a6.1
  have k0 := scaled_iff (z 0) _ _ a0.2
  have k1 := scaled_iff (z 1) _ _ a1.2
  have k2 := scaled_iff (z 2) _ _ a2.2
  have k3 := scaled_iff (z 3) _ _ a3.2
  have k4 := scaled_iff (z 4) _ _ a4.2
  have k5 := scaled_iff (z 5) _ _ a5.2
  have k6 := scaled_iff (z 6) _ _ a6.2
  constructor
  · intro h
    have b0 : contactValue (mk v z) (z 0) - (m0 + v.1 0) * D (z 0) ^ 7 = 0 := congrFun h 6
    have b1 : contactValue (mk v z) (z 1) - (m0 + v.1 0) * D (z 1) ^ 7 = 0 := congrFun h 8
    have b2 : contactValueReciprocal (mk v z) (z 2) + (m0 + v.1 0) * D (z 2) ^ 7 = 0 := congrFun h 10
    have b3 : contactValueReciprocal (mk v z) (z 3) - (m0 + v.1 0) * D (z 3) ^ 7 = 0 := congrFun h 12
    have b4 : contactValueReciprocal (mk v z) (z 4) + (m0 + v.1 0) * D (z 4) ^ 7 = 0 := congrFun h 14
    have b5 : contactValue (mk v z) (z 5) + (m0 + v.1 0) * D (z 5) ^ 7 = 0 := congrFun h 16
    have b6 : contactValue (mk v z) (z 6) - (m0 + v.1 0) * D (z 6) ^ 7 = 0 := congrFun h 18
    constructor <;> intro k <;> fin_cases k
    · exact h0.mp (by rw [g0]; linarith)
    · exact h1.mp (by rw [g1]; linarith)
    · exact h2.mp (by rw [g2]; linarith)
    · exact h3.mp (by rw [g3]; linarith)
    · exact h4.mp (by rw [g4]; linarith)
    · exact h5.mp (by rw [g5]; linarith)
    · exact h6.mp (by rw [g6]; linarith)
    · exact k0.mp (congrFun h 7)
    · exact k1.mp (congrFun h 9)
    · exact k2.mp (congrFun h 11)
    · exact k3.mp (congrFun h 13)
    · exact k4.mp (congrFun h 15)
    · exact k5.mp (congrFun h 17)
    · exact k6.mp (congrFun h 19)
  · rintro ⟨hE, hF⟩
    have b0 := h0.mpr (hE 0)
    have b1 := h1.mpr (hE 1)
    have b2 := h2.mpr (hE 2)
    have b3 := h3.mpr (hE 3)
    have b4 := h4.mpr (hE 4)
    have b5 := h5.mpr (hE 5)
    have b6 := h6.mpr (hE 6)
    rw [g0] at b0
    rw [g1] at b1
    rw [g2] at b2
    rw [g3] at b3
    rw [g4] at b4
    rw [g5] at b5
    rw [g6] at b6
    funext i
    fin_cases i
    · exact sub_eq_zero.mpr (cos_sin_circle _)
    · exact sub_eq_zero.mpr (cos_sin_circle _)
    · exact sub_eq_zero.mpr (cos_sin_circle _)
    · exact sub_eq_zero.mpr (cos_sin_circle _)
    · exact sub_eq_zero.mpr (cos_sin_circle _)
    · exact sub_eq_zero.mpr (cos_sin_circle _)
    · change contactValue (mk v z) (z 0) - (m0 + v.1 0) * D (z 0) ^ 7 = 0; linarith
    · exact k0.mpr (hF 0)
    · change contactValue (mk v z) (z 1) - (m0 + v.1 0) * D (z 1) ^ 7 = 0; linarith
    · exact k1.mpr (hF 1)
    · change contactValueReciprocal (mk v z) (z 2) + (m0 + v.1 0) * D (z 2) ^ 7 = 0; linarith
    · exact k2.mpr (hF 2)
    · change contactValueReciprocal (mk v z) (z 3) - (m0 + v.1 0) * D (z 3) ^ 7 = 0; linarith
    · exact k3.mpr (hF 3)
    · change contactValueReciprocal (mk v z) (z 4) + (m0 + v.1 0) * D (z 4) ^ 7 = 0; linarith
    · exact k4.mpr (hF 4)
    · change contactValue (mk v z) (z 5) + (m0 + v.1 0) * D (z 5) ^ 7 = 0; linarith
    · exact k5.mpr (hF 5)
    · change contactValue (mk v z) (z 6) - (m0 + v.1 0) * D (z 6) ^ 7 = 0; linarith
    · exact k6.mpr (hF 6)

/-- A point of the unit circle near `(cos θ, sin θ)` is `(cos (θ + δ), sin (θ + δ))` with small `δ`. -/
theorem near_phase (θ c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hc : |c - Real.cos θ| ≤ 31 / 1000000)
    (hs : |s - Real.sin θ| ≤ 31 / 1000000) :
    ∃ δ, |δ| ≤ 1 / 10000 ∧ Real.cos (θ + δ) = c ∧ Real.sin (θ + δ) = s := by
  have h0 := cos_sin_circle θ
  set C := Real.cos θ
  set S := Real.sin θ
  let σ := s * C - c * S
  let κ := c * C + s * S
  have h1 : κ ^ 2 + σ ^ 2 = 1 := by
    have : κ ^ 2 + σ ^ 2 = (c ^ 2 + s ^ 2) * (C ^ 2 + S ^ 2) := by simp only [κ, σ]; ring
    rw [this, h, h0, one_mul]
  have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hc2 hs2
  have hκ : 0 ≤ κ := by simp only [κ]; nlinarith
  have hσ : |σ| ≤ 62 / 1000000 := by
    have e : σ = (s - S) * C + -((c - C) * S) := by simp only [σ]; ring
    have hC : |C| ≤ 1 := Real.abs_cos_le_one θ
    have hS : |S| ≤ 1 := Real.abs_sin_le_one θ
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    have a1 := mul_le_mul hs hC (abs_nonneg _) (by norm_num)
    have a2 := mul_le_mul hc hS (abs_nonneg _) (by norm_num)
    linarith
  have hσ1 := abs_le.mp (hσ.trans (by norm_num : (62 / 1000000 : ℝ) ≤ 1))
  have hsin : Real.sin (Real.arcsin σ) = σ := Real.sin_arcsin hσ1.1 hσ1.2
  have hcos : Real.cos (Real.arcsin σ) = κ := by
    rw [Real.cos_arcsin, show 1 - σ ^ 2 = κ ^ 2 by linarith, Real.sqrt_sq hκ]
  refine ⟨Real.arcsin σ, ?_, ?_, ?_⟩
  · have h2 := Real.mul_abs_le_abs_sin (x := Real.arcsin σ)
      (abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin σ, Real.arcsin_le_pi_div_two σ⟩)
    rw [hsin] at h2
    have hpi := Real.pi_pos
    have hpi2 := Real.pi_lt_d2
    have h3 : 2 * |Real.arcsin σ| ≤ Real.pi * |σ| := by
      have := mul_le_mul_of_nonneg_left h2 hpi.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hpi.ne'] at this
    nlinarith [abs_nonneg σ]
  · rw [Real.cos_add, hsin, hcos]
    simp only [κ, σ]
    linear_combination c * h0
  · rw [Real.sin_add, hsin, hcos]
    simp only [κ, σ]
    linear_combination s * h0

theorem zt_size (k : Fin 7) : |zt k| ≤ 92 / 100 := by revert k; decide +kernel

/-- Contact times near the reference have half-angle coordinates near the reference. -/
theorem exists_time (k : Fin 7) (y : ℝ) (hy : |y| ≤ 5 / 10 ^ 11) :
    ∃ z : ℝ, ang (zr k) z = x0 k + y ∧ |z - zt k| ≤ 8 / 10 ^ 11 := by
  let b := Real.arctan (zt k)
  let e : ℝ := if zr k then -(y / 2) else y / 2
  have he : |e| ≤ 5 / 10 ^ 11 / 2 := by
    have : |y / 2| ≤ 5 / 10 ^ 11 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    simp only [e]
    split
    · rwa [abs_neg]
    · exact this
  have hb : |b| ≤ 92 / 100 := by
    have h1 := cast_abs_le (zt_size k)
    push_cast at h1
    exact Real.abs_arctan_le_abs.trans h1
  have ha : |b + e| ≤ 921 / 1000 := (abs_add_le _ _).trans (by linarith)
  have hpi := Real.pi_gt_three
  have ha' := abs_le.mp ha
  have hinv : Real.arctan (Real.tan (b + e)) = b + e := Real.arctan_tan (by linarith) (by linarith)
  refine ⟨Real.tan (b + e), ?_, ?_⟩
  · unfold ang x0 ang
    rw [hinv]
    simp only [e, b]
    split <;> ring
  · have cb : 57 / 100 ≤ Real.cos b := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := b)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at h3
      linarith
    have ca : 57 / 100 ≤ Real.cos (b + e) := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := b + e)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs] at h3
      linarith
    have ht : (zt k : ℝ) = Real.tan b := (Real.tan_arctan _).symm
    have hp : 57 / 100 * (57 / 100) ≤ Real.cos (b + e) * Real.cos b :=
      mul_le_mul ca cb (by norm_num) (by linarith)
    have hp0 : 0 < Real.cos (b + e) * Real.cos b := by linarith
    have hd : Real.tan (b + e) - Real.tan b = Real.sin e / (Real.cos (b + e) * Real.cos b) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ (by linarith) (by linarith)]
      congr 1
      nth_rw 3 [show e = (b + e) - b by ring]
      rw [Real.sin_sub]
    rw [ht, hd, abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    have h5 : |Real.sin e| ≤ |e| := by simpa using Real.abs_sin_sub_sin_le e 0
    linarith

theorem ref_cos (n : Fin 7) (c : ℚ) (h : |c - (cs (pr n) (pt n)).1| ≤ 1 / 10 ^ 12) :
    |(c : ℝ) - Real.cos (ph0 n)| ≤ 1 / 10 ^ 12 := by
  have h1 := cast_abs_le h
  push_cast at h1
  rwa [(cs_spec _ _).1] at h1

theorem ref_sin (n : Fin 7) (c : ℚ) (h : |c - (cs (pr n) (pt n)).2| ≤ 1 / 10 ^ 12) :
    |(c : ℝ) - Real.sin (ph0 n)| ≤ 1 / 10 ^ 12 := by
  have h1 := cast_abs_le h
  push_cast at h1
  rwa [(cs_spec _ _).2] at h1

theorem ref_rat (c t : ℚ) (h : |c - t| ≤ 1 / 10 ^ 12) : |(c : ℝ) - t| ≤ 1 / 10 ^ 12 := by
  have h1 := cast_abs_le h
  push_cast at h1
  exact h1

theorem join {a b c r s t : ℝ} (h1 : |a - b| ≤ r) (h2 : |c - b| ≤ s) (h : r + s ≤ t) : |a - c| ≤ t := by
  rw [abs_sub_comm] at h2
  have := abs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  linarith

theorem tight (v : X) (hv : Star v) (z : Fin 7 → ℝ) (hz : ∀ k, |z k - zt k| ≤ 8 / 10 ^ 11) : TightBox (mk v z) := by
  have hc : ∀ n, |Real.cos (phs v.1 n) - Real.cos (ph0 n)| ≤ 5 / 10 ^ 11 := fun n => by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [phs, add_sub_cancel_left]
    exact dl_abs _ _ (fun n => (hv.1 n).1) n
  have hs : ∀ n, |Real.sin (phs v.1 n) - Real.sin (ph0 n)| ≤ 5 / 10 ^ 11 := fun n => by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [phs, add_sub_cancel_left]
    exact dl_abs _ _ (fun n => (hv.1 n).1) n
  have C : ∀ (n : Fin 7) (c : ℚ), |c - (cs (pr n) (pt n)).1| ≤ 1 / 10 ^ 12 →
      |Real.cos (phs v.1 n) - c| ≤ 1 / 10 ^ 10 := fun n c h => join (hc n) (ref_cos n c h) (by norm_num)
  have S : ∀ (n : Fin 7) (c : ℚ), |c - (cs (pr n) (pt n)).2| ≤ 1 / 10 ^ 12 →
      |Real.sin (phs v.1 n) - c| ≤ 1 / 10 ^ 10 := fun n c h => join (hs n) (ref_sin n c h) (by norm_num)
  have Z : ∀ (k : Fin 7) (c : ℚ), |c - zt k| ≤ 1 / 10 ^ 12 → |z k - c| ≤ 1 / 10 ^ 10 :=
    fun k c h => join (hz k) (ref_rat c _ h) (by norm_num)
  have M : ∀ c : ℚ, |c - m0| ≤ 1 / 10 ^ 12 → |m0 + v.1 0 - c| ≤ 1 / 10 ^ 10 := fun c h =>
    join (b := m0) (r := 5 / 10 ^ 11) (by rw [add_sub_cancel_left]; exact (hv.1 0).1) (ref_rat c _ h) (by norm_num)
  intro i
  fin_cases i
  · exact C 1 (center 0) (by decide +kernel)
  · exact S 1 (center 1) (by decide +kernel)
  · exact C 2 (center 2) (by decide +kernel)
  · exact S 2 (center 3) (by decide +kernel)
  · exact C 3 (center 4) (by decide +kernel)
  · exact S 3 (center 5) (by decide +kernel)
  · exact C 4 (center 6) (by decide +kernel)
  · exact S 4 (center 7) (by decide +kernel)
  · exact C 5 (center 8) (by decide +kernel)
  · exact S 5 (center 9) (by decide +kernel)
  · exact C 6 (center 10) (by decide +kernel)
  · exact S 6 (center 11) (by decide +kernel)
  · exact Z 0 (center 12) (by decide +kernel)
  · exact Z 1 (center 13) (by decide +kernel)
  · exact Z 2 (center 14) (by decide +kernel)
  · exact Z 3 (center 15) (by decide +kernel)
  · exact Z 4 (center 16) (by decide +kernel)
  · exact Z 5 (center 17) (by decide +kernel)
  · exact Z 6 (center 18) (by decide +kernel)
  · exact M (center 19) (by decide +kernel)

/-- Any zero of the contact system in the isolating box comes from small unknowns `v`. -/
theorem box_form (r : Vec) (hr : InBox r) (he : equations r = 0) :
    ∃ (v : X) (z : Fin 7 → ℝ), r = mk v z ∧ (∀ i, |v.1 i| ≤ 1 / 10000 ∧ |v.2 i| ≤ 1 / 10000) ∧
      ∀ k, ang (zr k) (z k) = x0 k + v.2 k := by
  have hb : ∀ i, |r i - center i| ≤ 3 / 100000 := fun i => by
    rw [abs_le]; constructor <;> linarith [(hr i).1, (hr i).2]
  have P : ∀ (n : Fin 7) (i j : Fin 20), |center i - (cs (pr n) (pt n)).1| ≤ 1 / 10 ^ 12 →
      |center j - (cs (pr n) (pt n)).2| ≤ 1 / 10 ^ 12 → r i ^ 2 + r j ^ 2 - 1 = 0 →
      ∃ δ, |δ| ≤ 1 / 10000 ∧ Real.cos (ph0 n + δ) = r i ∧ Real.sin (ph0 n + δ) = r j := by
    intro n i j h1 h2 h3
    refine near_phase (ph0 n) (r i) (r j) (by linarith) ?_ ?_
    · have := ref_cos n _ h1
      rw [abs_sub_comm] at this
      exact join (hb i) this (by norm_num)
    · have := ref_sin n _ h2
      rw [abs_sub_comm] at this
      exact join (hb j) this (by norm_num)
  obtain ⟨δ1, b1, c1, s1⟩ := P 1 0 1 (by decide +kernel) (by decide +kernel) (congrFun he 0)
  obtain ⟨δ2, b2, c2, s2⟩ := P 2 2 3 (by decide +kernel) (by decide +kernel) (congrFun he 1)
  obtain ⟨δ3, b3, c3, s3⟩ := P 3 4 5 (by decide +kernel) (by decide +kernel) (congrFun he 2)
  obtain ⟨δ4, b4, c4, s4⟩ := P 4 6 7 (by decide +kernel) (by decide +kernel) (congrFun he 3)
  obtain ⟨δ5, b5, c5, s5⟩ := P 5 8 9 (by decide +kernel) (by decide +kernel) (congrFun he 4)
  obtain ⟨δ6, b6, c6, s6⟩ := P 6 10 11 (by decide +kernel) (by decide +kernel) (congrFun he 5)
  have b0 : |r 19 - m0| ≤ 1 / 10000 := by
    have := ref_rat (center 19) m0 (by decide +kernel)
    rw [abs_sub_comm] at this
    exact join (hb 19) this (by norm_num)
  let z : Fin 7 → ℝ := ![r 12, r 13, r 14, r 15, r 16, r 17, r 18]
  have Z : ∀ (k : Fin 7) (i : Fin 20), |center i - zt k| ≤ 1 / 10 ^ 12 →
      |ang (zr k) (r i) - x0 k| ≤ 1 / 10000 := by
    intro k i h
    have := ref_rat _ _ h
    rw [abs_sub_comm] at this
    have h1 : |r i - zt k| ≤ 4 / 100000 := join (hb i) this (by norm_num)
    exact (ang_lip _ _ _).trans (by linarith)
  have hz : ∀ k, |ang (zr k) (z k) - x0 k| ≤ 1 / 10000 := by
    intro k
    fin_cases k
    · exact Z 0 12 (by decide +kernel)
    · exact Z 1 13 (by decide +kernel)
    · exact Z 2 14 (by decide +kernel)
    · exact Z 3 15 (by decide +kernel)
    · exact Z 4 16 (by decide +kernel)
    · exact Z 5 17 (by decide +kernel)
    · exact Z 6 18 (by decide +kernel)
  let p : Fin 7 → ℝ := ![r 19 - m0, δ1, δ2, δ3, δ4, δ5, δ6]
  refine ⟨(p, fun k => ang (zr k) (z k) - x0 k), z, ?_, ?_, fun k => by ring⟩
  · have q1 : phs p 1 = ph0 1 + δ1 := by simp [phs, dl, p]
    have q2 : phs p 2 = ph0 2 + δ2 := by simp [phs, dl, p]
    have q3 : phs p 3 = ph0 3 + δ3 := by simp [phs, dl, p]
    have q4 : phs p 4 = ph0 4 + δ4 := by simp [phs, dl, p]
    have q5 : phs p 5 = ph0 5 + δ5 := by simp [phs, dl, p]
    have q6 : phs p 6 = ph0 6 + δ6 := by simp [phs, dl, p]
    unfold mk
    simp only [q1, q2, q3, q4, q5, q6, c1, c2, c3, c4, c5, c6, s1, s2, s3, s4, s5, s6]
    funext i
    fin_cases i <;> try rfl
    change r 19 = m0 + (r 19 - m0)
    ring
  · intro i
    refine ⟨?_, hz i⟩
    fin_cases i
    exacts [b0, b1, b2, b3, b4, b5, b6]

theorem mk_feasible (v : X) (hv : Star v) (z : Fin 7 → ℝ) :
    Feasible (mk v z 0) (mk v z 1) (mk v z 2) (mk v z 3) (mk v z 4) (mk v z 5) (mk v z 6) (mk v z 7)
      (mk v z 8) (mk v z 9) (mk v z 10) (mk v z 11) (mk v z 19) :=
  (feasible_iff_angular (phs v.1 1) (phs v.1 2) (phs v.1 3) (phs v.1 4) (phs v.1 5) (phs v.1 6)
    (m0 + v.1 0)).mpr fun x => by
      rw [← wv_eq _ (phs_zero _)]
      exact star_peak v hv x

theorem tau_large : m0 + 1 / 10 ^ 10 ≤ 13197031 / 5000000 := by decide +kernel

theorem sector_unique (v : X) (hv : Star v) (z : Fin 7 → ℝ) {c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m : ℝ}
    (hf : Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m) (h₂ : 0 ≤ c₂) (h₂' : 0 ≤ s₂) (hm : m ≤ mk v z 19) :
    c₂ = mk v z 0 ∧ s₂ = mk v z 1 ∧ c₃ = mk v z 2 ∧ s₃ = mk v z 3 ∧ c₄ = mk v z 4 ∧ s₄ = mk v z 5 ∧
      c₅ = mk v z 6 ∧ s₅ = mk v z 7 ∧ c₆ = mk v z 8 ∧ s₆ = mk v z 9 ∧ c₇ = mk v z 10 ∧ s₇ = mk v z 11 ∧
      m = mk v z 19 := by
  change m ≤ m0 + v.1 0 at hm
  have ht : m ≤ Cover.tau := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr tau_large
    push_cast at h1
    have h2 := (abs_le.mp (hv.1 0).1).2
    unfold Cover.tau
    linarith
  obtain ⟨a, rfl, rfl⟩ := circle_phases _ _ hf.1.1
  obtain ⟨b, rfl, rfl⟩ := circle_phases _ _ hf.1.2.1
  obtain ⟨c, rfl, rfl⟩ := circle_phases _ _ hf.1.2.2.1
  obtain ⟨d, rfl, rfl⟩ := circle_phases _ _ hf.1.2.2.2.1
  obtain ⟨e, rfl, rfl⟩ := circle_phases _ _ hf.1.2.2.2.2.1
  obtain ⟨f, rfl, rfl⟩ := circle_phases _ _ hf.1.2.2.2.2.2
  obtain ⟨δ, hδ, ⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩, ⟨x5, y5⟩, ⟨x6, y6⟩⟩ :=
    far_field a b c d e f h₂ h₂' fun x => ((feasible_iff_angular ..).mp hf x).trans ht
  rw [x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, feasible_iff_angular] at hf
  have hw : ∀ x, |wv (phs δ) x| ≤ m := fun x => by
    rw [wv_eq _ (phs_zero _)]; exact hf x
  have ho := local_opt v hv δ hδ fun x => (hw x).trans hm
  have hp : phs δ = phs v.1 := by
    funext n
    by_cases hn : n = 0
    · rw [hn, phs_zero, phs_zero]
    · simp only [phs, dl, hn, ite_false, ho n hn]
  have hm' : m0 + v.1 0 ≤ m := by
    have h1 := hw (x0 0 + v.2 0)
    rw [hp] at h1
    have h2 := hv.2.1 0
    unfold E at h2
    have h3 := le_abs_self ((sg 0 : ℝ) * wv (phs v.1) (x0 0 + v.2 0))
    rw [abs_mul, sg_real, one_mul] at h3
    linarith
  rw [x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, hp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_antisymm hm hm'⟩

end Loc

open Loc

theorem orbit_of_feasible_le (v : X) (hv : Star v) (z : Fin 7 → ℝ) {c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m : ℝ}
    (hf : Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m) (hm : m ≤ mk v z 19) :
    Orbit (mk v z) c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ ∧ m = mk v z 19 := by
  let ε : ℝ := if 0 ≤ c₂ then 1 else -1
  let η : ℝ := if 0 ≤ ε * s₂ then 1 else -1
  have hε : ε = -1 ∨ ε = 1 := by unfold ε; split <;> simp
  have hη : η = -1 ∨ η = 1 := by unfold η; split <;> simp
  have hc : 0 ≤ ε * c₂ := by unfold ε; split <;> linarith
  have hs : 0 ≤ ε * η * s₂ := by
    rw [mul_comm ε η, mul_assoc]
    unfold η; split <;> linarith
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hm'⟩ :=
    sector_unique v hv z (feasible_transform hε hη hf) hc hs hm
  refine ⟨⟨ε, η, hε, hη, ?_⟩, hm'⟩
  rcases hε with hh | hh <;> rcases hη with hh' | hh' <;>
    simp only [hh, hh', neg_mul, one_mul, neg_neg] at * <;>
    exact ⟨by linarith only [h₁], by linarith only [h₂], h₃, by linarith only [h₄],
      by linarith only [h₅], by linarith only [h₆], h₇, by linarith only [h₈],
      by linarith only [h₉], by linarith only [h₁₀], h₁₁, by linarith only [h₁₂]⟩

theorem feasible_iff_orbit (v : X) (hv : Star v) (z : Fin 7 → ℝ) (c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ : ℝ) :
    Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ (mk v z 19) ↔
      Orbit (mk v z) c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ := by
  constructor
  · intro h
    exact (orbit_of_feasible_le v hv z h le_rfl).1
  · rintro ⟨ε, η, hε, hη, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact feasible_transform hε hη (mk_feasible v hv z)

theorem feasible_lower (v : X) (hv : Star v) (z : Fin 7 → ℝ) {c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m : ℝ}
    (hf : Feasible c₂ s₂ c₃ s₃ c₄ s₄ c₅ s₅ c₆ s₆ c₇ s₇ m) : mk v z 19 ≤ m := by
  by_contra! hn
  exact hn.ne (orbit_of_feasible_le v hv z hf hn.le).2

theorem peak_optimality (v : X) (hv : Star v) (z : Fin 7 → ℝ) (a b c d e f g : ℝ) :
    mk v z 19 / Real.sqrt 14 ≤ peak a b c d e f g ∧
    (peak a b c d e f g = mk v z 19 / Real.sqrt 14 ↔
      Orbit (mk v z) (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a))
        (Real.cos (c - 3 * a)) (Real.sin (c - 3 * a))
        (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
        (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a))
        (Real.cos (f - 6 * a)) (Real.sin (f - 6 * a))
        (Real.cos (g - 7 * a)) (Real.sin (g - 7 * a))) := by
  have hp : 0 < Real.sqrt 14 := by positivity
  have hf : Feasible (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a))
      (Real.cos (c - 3 * a)) (Real.sin (c - 3 * a))
      (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
      (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a))
      (Real.cos (f - 6 * a)) (Real.sin (f - 6 * a))
      (Real.cos (g - 7 * a)) (Real.sin (g - 7 * a)) (peak a b c d e f g * Real.sqrt 14) := by
    rw [feasible_iff_period, mul_div_cancel_right₀ _ hp.ne', ← peak_le_iff]
  have hle : mk v z 19 / Real.sqrt 14 ≤ peak a b c d e f g :=
    (div_le_iff₀ hp).2 (feasible_lower v hv z hf)
  refine ⟨hle, ?_⟩
  rw [← feasible_iff_orbit v hv z, feasible_iff_period, ← peak_le_iff]
  exact ⟨Eq.le, fun h => le_antisymm h hle⟩

/-- Exact minimum of the peak and of the crest factor, and all optimizing phases, for seven equal consecutive
harmonics. -/
theorem caseA :
    ∃ q : Vec,
      InBox q ∧ TightBox q ∧ equations q = 0 ∧
      (∀ r : Vec, InBox r ∧ equations r = 0 → r = q) ∧
      Feasible (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) (q 19) ∧
      optimalPeak = q 19 / Real.sqrt 14 ∧
      optimalCrestFactor = 2 * (q 19 / Real.sqrt 14) ∧
      (∃ a b c d e f g : ℝ, peak a b c d e f g = q 19 / Real.sqrt 14) ∧
      ∀ a b c d e f g : ℝ,
        (∃ t ∈ Set.Icc (0 : ℝ) 1, |unitWave a b c d e f g t| = peak a b c d e f g) ∧
        q 19 / Real.sqrt 14 ≤ peak a b c d e f g ∧
        (peak a b c d e f g = q 19 / Real.sqrt 14 ↔
          Orbit q (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a))
            (Real.cos (c - 3 * a)) (Real.sin (c - 3 * a))
            (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
            (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a))
            (Real.cos (f - 6 * a)) (Real.sin (f - 6 * a))
            (Real.cos (g - 7 * a)) (Real.sin (g - 7 * a))) ∧
        rms a b c d e f g = 1 / 2 ∧ crestFactor a b c d e f g = 2 * peak a b c d e f g := by
  obtain ⟨v, hv⟩ := exists_zero
  have hv' : Star v := hv
  choose z hz hzt using fun k => exists_time k (v.2 k) (hv.1 k).2
  have hq := tight v hv' z hzt
  have hbox : InBox (mk v z) := fun i => by
    have := abs_le.mp (hq i)
    constructor <;> linarith [this.1, this.2]
  have he : equations (mk v z) = 0 := (equations_iff v z hz).mpr hv.2
  have hu : ∀ r : Vec, InBox r ∧ equations r = 0 → r = mk v z := by
    rintro r ⟨hr, hre⟩
    obtain ⟨w, y, rfl, hw, hy⟩ := box_form r hr hre
    have h0 := (equations_iff w y hy).mp hre
    have hvs : ∀ i, |v.1 i| ≤ 1 / 10000 ∧ |v.2 i| ≤ 1 / 10000 := fun i =>
      ⟨(hv.1 i).1.trans (by norm_num), (hv.1 i).2.trans (by norm_num)⟩
    have h1 := unique_zero w v hw hvs h0.1 h0.2 hv.2.1 hv.2.2
    subst h1
    have h2 : y = z := funext fun k => ang_injective _ _ _ ((hy k).trans (hz k).symm)
    rw [h2]
  have hf := mk_feasible v hv' z
  have ha : peak 0 (phs v.1 1) (phs v.1 2) (phs v.1 3) (phs v.1 4) (phs v.1 5) (phs v.1 6) =
      mk v z 19 / Real.sqrt 14 := by
    refine le_antisymm ((peak_le_iff ..).mpr ((feasible_iff_period ..).mp ?_)) (peak_optimality v hv' z ..).1
    simp only [mul_zero, sub_zero]
    exact hf
  have hbest : IsLeast {u | ∃ a b c d e f g : ℝ, peak a b c d e f g = u} (mk v z 19 / Real.sqrt 14) := by
    refine ⟨⟨_, _, _, _, _, _, _, ha⟩, ?_⟩
    rintro _ ⟨a, b, c, d, e, f, g, rfl⟩
    exact (peak_optimality v hv' z a b c d e f g).1
  have hcrest : IsLeast {u | ∃ a b c d e f g : ℝ, crestFactor a b c d e f g = u}
      (2 * (mk v z 19 / Real.sqrt 14)) := by
    refine ⟨⟨_, _, _, _, _, _, _, by rw [crestFactor_eq, ha]⟩, ?_⟩
    rintro _ ⟨a, b, c, d, e, f, g, rfl⟩
    rw [crestFactor_eq]
    exact mul_le_mul_of_nonneg_left (peak_optimality v hv' z a b c d e f g).1 (by norm_num)
  refine ⟨mk v z, hbox, hq, he, hu, hf, hbest.csInf_eq, hcrest.csInf_eq, ⟨_, _, _, _, _, _, _, ha⟩, ?_⟩
  intro a b c d e f g
  obtain ⟨hle, hiff⟩ := peak_optimality v hv' z a b c d e f g
  exact ⟨peak_attains a b c d e f g, hle, hiff, rms_eq a b c d e f g, crestFactor_eq a b c d e f g⟩

/-- Decimals of the two optimal values. -/
theorem optimal_decimals :
    (0.7054107189 < optimalPeak ∧ optimalPeak < 0.7054107191) ∧
      1.4108214378 < optimalCrestFactor ∧ optimalCrestFactor < 1.4108214380 := by
  obtain ⟨q, -, hq, -, -, -, hp, hc, -⟩ := caseA
  have h := abs_le.mp (hq 19)
  have hcen : ((center 19 : ℚ) : ℝ) = 2.639405227348 := by
    rw [show center 19 = 2.639405227348 by decide +kernel]
    norm_num
  rw [hcen] at h
  have h0 : 0 < Real.sqrt 14 := by positivity
  have h1 : 3.74165738677 < Real.sqrt 14 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 14 < 3.74165738678 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : 0.7054107189 < q 19 / Real.sqrt 14 := by rw [lt_div_iff₀ h0]; linarith [h.1]
  have h4 : q 19 / Real.sqrt 14 < 0.7054107191 := by rw [div_lt_iff₀ h0]; linarith [h.2]
  have h5 : 1.4108214378 < 2 * (q 19 / Real.sqrt 14) := by
    rw [← mul_div_assoc, lt_div_iff₀ h0]; linarith [h.1]
  have h6 : 2 * (q 19 / Real.sqrt 14) < 1.4108214380 := by
    rw [← mul_div_assoc, div_lt_iff₀ h0]; linarith [h.2]
  rw [hp, hc]
  exact ⟨⟨h3, h4⟩, h5, h6⟩

end CFM.Seven
