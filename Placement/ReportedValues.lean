module
public import Mathlib.Tactic

/-!
# Arithmetic checks for the archived numerical tables

The CSV entries and the values from checks.txt are decimal inputs.
These lemmas verify only arithmetic and rounding. They do not bound
the errors of either differential equation solver or spatial discretization.
All finite decimals below denote exact real numbers.
-/

@[expose] public section
noncomputable section
namespace PlacementProofs.ReportedValues

/-- Strict half-unit check for the final printed place. -/
def rounds (x printed place : ℝ) : Prop := |x-printed| < place/2

/-- In Table 1 the factor restoring physical concentration is δ ε². -/
def gap (ε flat placed : ℝ) := 0.4 * ε^2 * |placed-flat|

/-- Arguments in finite.csv order, omitting only the rate label. Check
the nominal and exported seed sizes separately, so the final few digits
of the floating-point export need no implicit identification. -/
def row (ε seconds flat placed raw disagreement nominal center printed place : ℝ) : Prop :=
  rounds seconds center 0.01 ∧ flat < placed ∧
  rounds (gap nominal flat placed) printed place ∧
  rounds (gap ε flat placed) printed place ∧ rounds raw printed place ∧
  |gap ε flat placed - raw| < raw * 1e-15 ∧
  0 ≤ disagreement ∧ disagreement < 3e-14

theorem table1_e1_D25 :
    row 0.1000000000000000056 230.2585092994045510
      0.4939001244669472546 0.5446419535861742878
      0.0002029673164769081801 0.00000000000001326716514427062066
      1e-1 230.26 2.030e-4 1e-7 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e1_D50 :
    row 0.1000000000000000056 230.2585092994045510
      0.4939001244669504187 0.5113962875552171550
      0.00006998465235306696429 0.00000000000001010302952408892452
      1e-1 230.26 6.998e-5 1e-8 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e1_D75 :
    row 0.1000000000000000056 230.2585092994045510
      0.4939001244669519175 0.5009521183352142470
      0.00002820797547304932382 0.000000000000008715250743307478842
      1e-1 230.26 2.821e-5 1e-8 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e2_D25 :
    row 0.01000000000000000021 460.5170185988091021
      0.4732769496016538402 0.6242951974277992644
      0.000006040729913045817723 0.00000000000001620925615952728549
      1e-2 460.52 6.041e-6 1e-9 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e2_D50 :
    row 0.01000000000000000021 460.5170185988091021
      0.4732769496016564492 0.4883322920002799994
      0.0000006022136959449420685 0.00000000000001737499033538369986
      1e-2 460.52 6.022e-7 1e-10 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e2_D75 :
    row 0.01000000000000000021 460.5170185988091021
      0.4732769496016565602 0.4751450938212831154
      0.00000007472576878506221266 0.00000000000001798561299892753595
      1e-2 460.52 7.473e-8 1e-11 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e3_D25 :
    row 0.001000000000000000021 690.7755278982136815
      0.4714421930097855706 0.9502768720635003108
      0.0000001915338716214858958 0.00000000000001842970220877759857
      1e-3 690.78 1.915e-7 1e-10 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e3_D50 :
    row 0.001000000000000000021 690.7755278982136815
      0.4714421930097850155 0.4861020055754349256
      0.000000005863925026259964095 0.00000000000001648681191568357463
      1e-3 690.78 5.864e-9 1e-12 := by
  norm_num [row,rounds,gap,abs_lt]

theorem table1_e3_D75 :
    row 0.001000000000000000021 690.7755278982136815
      0.4714421930097843494 0.4719751577367558015
      0.0000000002131858907885808578 0.00000000000001565414464721470722
      1e-3 690.78 2.132e-10 1e-13 := by
  norm_num [row,rounds,gap,abs_lt]

/-- The decimal strings in the first three lines of checks.txt agree
with the last archived CSV rows at the precision of each string. -/
theorem endpoint_exports :
    rounds (-5.370838953817818731e-9) (-5.370838953817819e-9) 1e-24 ∧
    rounds 0.4712412391263056111 0.4712412391263056 1e-16 ∧
    rounds (-0.2982867613747203772) (-0.2982867613747204) 1e-16 ∧
    rounds 0.4858529295552398430 0.48585292955523984 1e-17 ∧
    rounds 0.1250000175836055161 0.12500001758360552 1e-17 ∧
    rounds (-0.2982867613747174906) (-0.2982867613747175) 1e-16 ∧
    rounds 0.4712412460485866372 0.47124124604858664 1e-17 ∧
    rounds 0.1250000175836056826 0.12500001758360568 1e-17 := by
  norm_num [rounds,abs_lt]

/-- The D_C = 25 endpoints give a factor between 9.43 and 9.44
for the normalized gap, with the absolute gap falling over 1000-fold. -/
theorem finite_trend :
    let early := (0.5446419535861742878:ℝ) - 0.4939001244669472546
    let late := (0.9502768720635003108:ℝ) - 0.4714421930097855706
    9.43 * early < late ∧ late < 9.44 * early ∧
    1000 * (0.4 * 0.001^2 * late) < 0.4 * 0.1^2 * early := by
  norm_num

/-- Half the computed middle gap strictly exceeds the conservative
quoted bound on the error of each measurement. -/
theorem conservative_sigma :
    let g := gap 0.01 0.4732769496016564492 0.4883322920002799994
    3.01e-7 < g/2 ∧ rounds (g/2) 3.01e-7 1e-9 ∧
    2 * (3.01e-7 : ℝ) < 6.022136959449420685e-7 ∧
    ∀ σ : ℝ, σ < 3.01e-7 → 2*σ < g := by
  intro g
  have hg : 3.01e-7 < g/2 := by norm_num [g,gap]
  refine ⟨hg,?_,?_,fun σ h => by linarith⟩ <;> norm_num [g,gap,rounds,abs_lt]

/-- Columns M_A/mT and A_1 from the final T = 16 rows of flat.csv,
placed.csv and altered.csv, in that order. -/
theorem table2 :
    rounds (-5.370838953817818731e-9) 0 1e-6 ∧
    rounds 0.4712412391263056111 0.471241239 1e-9 ∧
    rounds (-0.2982867613747203772) (-0.298287) 1e-6 ∧
    rounds 0.4858529295552398430 0.485852930 1e-9 ∧
    rounds (-0.2982867613747174906) (-0.298287) 1e-6 ∧
    rounds 0.4712412460485866372 0.471241246 1e-9 := by
  norm_num [rounds,abs_lt]

theorem return_removed :
    let flat := (0.4712412391263056111 : ℝ)
    let placed := (0.4858529295552398430 : ℝ)
    let altered := (0.4712412460485866372 : ℝ)
    |altered-flat| < 7e-9 ∧ 0.0146 < placed-flat ∧
    1000000 * |altered-flat| < |placed-flat| ∧
    |(-0.2982867613747203772:ℝ) - (-0.2982867613747174906)| < 3e-15 ∧
    rounds (100*placed) 48.6 0.1 ∧ rounds (100*flat) 47.1 0.1 ∧
    rounds (-0.2982867613747203772) (-0.298) 0.001 := by
  norm_num [rounds,abs_lt]

/-- The last two lines of checks.txt compare the two resolutions. -/
theorem refinement :
    |(0.48585292955523984:ℝ)-0.4858529295180564| < 4e-11 ∧
    |(0.4997838117602502:ℝ)-0.4997838117368141| < 4e-11 := by
  norm_num [abs_lt]

/-- The two numerical values for the equal-load control agree in the
displayed places. The exact analytic identity is independent of this check. -/
theorem equal_load :
    rounds 0.13387942363824346 0.133879423638 1e-12 ∧
    rounds 0.13387942363822875 0.133879423638 1e-12 ∧
    |(0.13387942363824346:ℝ)-0.13387942363822875| < 1.5e-14 := by
  norm_num [rounds,abs_lt]

/-- The two mean runs in checks.txt, for biases −1/2 and +1/2. -/
theorem opposite_bias :
    rounds 0.2982867951240117 0.298287 1e-6 ∧
    rounds (-0.2982867951282225) (-0.298287) 1e-6 ∧
    rounds 0.4858529014806427 0.485853 1e-6 ∧
    rounds 0.4858529014803883 0.485853 1e-6 ∧
    |(0.4858529014806427:ℝ)-0.4858529014803883| < 3e-13 ∧
    |(0.2982867951240117:ℝ)-0.2982867951282225| < 5e-12 := by
  norm_num [rounds,abs_lt]

/-- The extra-mode readings for coefficients −0.2, 0 and +0.2,
followed by the separate bounded-mixing diagnostic. -/
theorem controls :
    rounds 0.48307830963384585 0.483078 1e-6 ∧
    rounds 0.4830781518850166 0.483078 1e-6 ∧
    rounds 0.48307801398490346 0.483078 1e-6 ∧
    |(0.48307830963384585:ℝ)-0.48307801398490346| < 3e-7 ∧
    |(0.4999999999811243:ℝ)-0.5| < 2e-11 ∧
    rounds 0.07393368015360144 0.073934 1e-6 := by
  norm_num [rounds,abs_lt]

end PlacementProofs.ReportedValues
end
