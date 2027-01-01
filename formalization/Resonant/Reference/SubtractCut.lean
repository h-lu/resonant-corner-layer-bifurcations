module
public import Resonant.Reference.LiftBound

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

def gapProfile (T : Collar d) (W : Coeff N) (χ : Line) (σ : ℝ) :=
  let A := via T (deficit (W 0) (ratio T) σ)
  A - coeff (fun z : E N × ℝ => χ z.2) * center A

def traceFirst (T : Collar d) (W : Coeff N) (χ : Line) (σ : ℝ) :=
  via T (W 1) + time _ * peel (gapProfile T W χ σ)

lemma Tube.gapProfile (hw : Tube v d D T W) (hd : Geometry d)
    (hc : Cut χ d.r₀) (hσ : Side σ) :
    Symbol (chart T) σ (-2) (RefBuild.gapProfile T W χ σ) := by
  have ha := via_sym hd (hw.deficit hd hσ (-2))
  exact ha.minus ((center_symbol ha (chart_open T) (chart_star T)).by_coeff
    (fun z _ => hc.2.1.contDiffAt.comp (f := Prod.snd) z contDiffAt_snd) (chart_open T))
    (chart_open T)

lemma Tube.traceFirst (hw : Tube v d D T W) (hd : Geometry d)
    (hc : Cut χ d.r₀) (hσ : Side σ) :
    Symbol (chart T) σ (-1) (RefBuild.traceFirst T W χ σ) := by
  have hp := peel_symbol (hw.gapProfile hd hc hσ) (chart_open T) (chart_star T)
  exact (via_sym hd (hw.bound 1 σ hσ)).plus
    (((panel_time T σ hσ).mul hp (chart_open T)).mono (by decide)) (chart_open T)

lemma gap_zero (hc : Cut χ d.r₀) (T : Collar d) (W : Coeff N) (σ s : ℝ) (y : E N) :
    gapProfile T W χ σ (y,0) s = 0 := by
  have he : χ 0 = 1 := hc.2.2.1.self_of_nhds
  simp [gapProfile,center,coeff,he]

lemma no_abs (hr : |r| < T.R) (hd : Geometry d) (hy : y ∈ d.surface)
    (hσ : Side σ) (hs : 0 ≤ σ*r) :
    (if r = 0 then 0 else |d.q (d.atR y r)|) = ratio T (d.atR y r) * (σ*r) := by
  by_cases hz : r = 0
  · simp [hz]
  have hx := atR_mem hd hy hr
  rw [ite_eq_right hz,ratio_mul hd hx,(T.inverse _ hy _ hr).1,abs_mul,
    abs_of_pos ((ratio_pos hd T).2 _ hx),side_abs hσ hs]

lemma Tube.gap_value (hw : Tube v d D T W) (hd : Geometry d)
    (hD : Label d D) (hy : y ∈ d.surface) (hr : |r| < T.R)
    (hσ : Side σ) (hs : 0 ≤ σ*r) (hh : 0 < h) (χ : Line) :
    h * RefBuild.gapProfile T W χ σ (y,r) (r/h) =
      h * W 0 (d.atR y r) (r/h) -
        (if r = 0 then 0 else |d.q (d.atR y r)|) - innerTerm v d D χ h y r := by
  have ht : 0 ≤ σ*(r/h) := by rw [← mul_div_assoc]; exact div_nonneg hs hh.le
  simp only [RefBuild.gapProfile,Pi.sub_apply,Pi.mul_apply,coeff,center,
    via_value hd T hy,show d.atR y 0 = y by simp [Data.atR],
    RefBuild.deficit,slopeModel,ratio_at hd T hy,hw.at_surface hd hD hy,
    no_abs hr hd hy hσ hs,innerTerm,side_abs hσ ht]
  field_simp

lemma Tube.first_value (hw : Tube v d D T W) (hd : Geometry d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hy : y ∈ d.surface) (hr : |r| < T.R)
    (hσ : Side σ) (hs : 0 ≤ σ*r) (hh : 0 < h) :
    h^2 * RefBuild.traceFirst T W χ σ (y,r) (r/h) =
      h * (W 0 (d.atR y r) (r/h) + h * W 1 (d.atR y r) (r/h)) -
        (if r = 0 then 0 else |d.q (d.atR y r)|) - innerTerm v d D χ h y r := by
  have he := hw.gap_value hd hD hy hr hσ hs hh χ
  have hp := peel_eq (hw.gapProfile hd hc hσ).reg (chart_star T)
    (show (y,r) ∈ chart T from ⟨(T.near hd hy).self_of_nhds,hr⟩) (r/h)
  rw [gap_zero hc,zero_add] at hp
  rw [hp] at he
  simp only [RefBuild.traceFirst,Pi.add_apply,Pi.mul_apply,time,via_value hd T hy]
  field_simp
  linear_combination he

end Corner.RefBuild
