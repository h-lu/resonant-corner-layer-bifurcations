module
public import Resonant.Reference.PhysicalRate
public import Resonant.Reference.TraceRead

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

lemma W_joint (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hy : y ∈ d.surface) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (W₀ v d D)) (y,s) := by
  have hw : ContDiff ℝ ∞ (if y ∈ D then v.lower else v.upper) := by
    split
    · exact hv.lower.smooth
    · exact hv.upper.smooth
  have hk : ContDiffAt ℝ ∞ d.κ y :=
    (smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le (by simp))).norm ℝ
      (norm_pos_iff.mp (hd.positive y hy))
  have hp := hk.comp (f := (Prod.fst : E N × ℝ → E N)) (y,s) contDiffAt_fst
  have ht (c : ℝ) : ContDiffAt ℝ ∞ (fun z : E N × ℝ => (d.κ z.1)^c) (y,s) :=
    hp.rpow_const_of_ne (hd.positive y hy).ne'
  have hr := (ht (2/3)).mul (hw.contDiffAt.comp
    (f := fun z : E N × ℝ => (d.κ z.1)^(1/3:ℝ) * z.2) (y,s)
    ((ht (1/3)).mul contDiffAt_snd))
  exact hr.congr_of_eventuallyEq
    ((continuousAt_fst.eventually (Zoom.W_choice (v := v) hd hD hy)).mono fun z hz => hz z.2)

lemma innerTerm_reg (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hy : y ∈ d.surface) (hh : 0 < h) (r : ℝ) (χ : Line) :
    ContDiffAt ℝ ∞ (fun z : Coord N => innerTerm v d D χ z.1 z.2.1 r) (h,y,r) := by
  have hk : ContDiffAt ℝ ∞ d.κ y :=
    (smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le (by simp))).norm ℝ
      (norm_pos_iff.mp (hd.positive y hy))
  have hf : ContDiffAt ℝ ∞ (fun z : Coord N => r / z.1) (h,y,r) :=
    contDiffAt_const.div contDiffAt_fst hh.ne'
  have ha : ContDiffAt ℝ ∞ (fun z : Coord N => |r / z.1|) (h,y,r) := by
    refine (show ContDiffAt ℝ ∞ (fun z : Coord N => |r| / z.1) (h,y,r) from
      contDiffAt_const.div contDiffAt_fst hh.ne').congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hh)] with z hz
    exact (abs_div ..).trans (by rw [abs_of_pos (show 0 < z.1 from hz)])
  exact (contDiffAt_fst.mul contDiffAt_const).mul
    (((W_joint hd hv hD hy (r/h)).comp (f := fun z : Coord N => (z.2.1,r/z.1))
      (h,y,r) (contDiffAt_snd.fst.prodMk hf)).sub
      ((hk.comp (f := fun z : Coord N => z.2.1) (h,y,r) contDiffAt_snd.fst).mul ha))

lemma traceAbs_reg (hd : Geometry d) (hy : y ∈ d.surface) (hr : |r| ≤ d.r₀) :
    ContDiffAt ℝ ∞ (fun z => if r = 0 then 0 else |d.q (d.atR z r)|) y := by
  by_cases he : r = 0
  · simp only [he,ite_true]; exact contDiffAt_const
  simp only [ite_eq_right he]
  obtain ⟨T⟩ := collar hd
  have hx := at_band hd T hy hr
  have hk := band_region T hx
  have hn : d.q (d.atR y r) ≠ 0 := by
    rw [ratio_mul hd hk,(T.inverse _ hy _ (hr.trans_lt T.radius)).1]
    exact mul_ne_zero ((ratio_pos hd T).2 _ hk).ne' he
  have hg := (hd.gap_smooth _ hx.1).comp (f := fun z => d.atR z r) y
    ((atR_smooth hd hy r).comp (f := fun z => (z,r)) y (contDiffAt_id.prodMk contDiffAt_const))
  simpa only [Real.norm_eq_abs,Function.comp_apply] using! hg.norm ℝ hn

lemma trace_reg (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hf : SmoothN d f) (χ : Line) (σ : ℝ) :
    OnTrace d (.trace σ) fun z => ContDiffAt ℝ ∞ (freeze (actualTrace v d D f χ) z.2.2) z := by
  filter_upwards [small,hf] with h hh hf y hy r hr
  have hx := place_band hd hy hr
  let X := fun z : Coord N => d.atR z.2.1 r
  have ha : ContDiffAt ℝ ∞ X (h,y,r) := (atR_smooth hd hy r).comp
    (f := fun z : Coord N => (z.2.1,r)) (h,y,r) (contDiffAt_snd.fst.prodMk contDiffAt_const)
  have hb := (traceAbs_reg hd hy (r := r) hr.1).comp (f := fun z : Coord N => z.2.1)
    (h,y,r) contDiffAt_snd.fst
  have hu := (hf.2 _ hx.1).comp (f := fun z : Coord N => (z.1,X z)) (h,y,r)
    (contDiffAt_fst.prodMk ha)
  exact ((hu.sub ((hd.mean_smooth _ hx.1).comp (f := X) _ ha)).sub hb).sub
    (innerTerm_reg hd hv hD hy hh.1 r χ)

end Corner.RefBuild
