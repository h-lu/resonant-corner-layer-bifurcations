module
public import Resonant.FormSpeed.Cutoff

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


def order (i : Axis) : ℝ := ![0,0,1] i

lemma axis (i : Axis) (hh : 0 < h) :
    HasDerivAt (fun t => FlatForm.wt t i) (order i * FlatForm.wt h i / h) h := by
  fin_cases i
  · simpa [order,FlatForm.wt] using hasDerivAt_const h (1:ℝ)
  · simpa [order,FlatForm.wt] using hasDerivAt_const h (1:ℝ)
  simpa [order,FlatForm.wt,hh.ne'] using hasDerivAt_id' h

lemma identity (hm : ModelSmooth M) (ht : M.toroidal = false)
    (hs : S.L.potential = v.lower) (hd : ∀ᶠ t in 𝓝 q.h, OpTime.Regular M t)
    (hl : Real.log q.h ≤ -1)
    (he : DifferentiableAt ℝ (fun t => raw v M i₀ j₀ t q.p) q.h) :
    slope S M i₀ j₀ q.h q.p =
      pulse M q * raw v M i₀ j₀ q.h q.p +
        switch M q.h q.p.1 * (q.h * dot (raw v M i₀ j₀) q.h q.p +
          (order i₀ + order j₀)*raw v M i₀ j₀ q.h q.p) := by
  have hp := hd.self_of_nhds.hp
  have hi := Shear.wt_pos hp i₀
  have hj := Shear.wt_pos hp j₀
  have hw := (cutoff_rate (frame hm) hp hl q.p.1).differentiableAt.hasDerivAt
  have hu := ((hw.mul he.hasDerivAt).mul (axis i₀ hp)).mul (axis j₀ hp)
  have hg := hu.congr_of_eventuallyEq (f₁ := fun t => Strip.correction S M t i₀ j₀ q.p)
    (hd.mono fun t h => restore hm ht hs h.toValid _ _ _)
  rw [slope,dot,hg.deriv,pulse,dot]
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem bounds (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hs : S.L.potential = v.lower) (i j : Axis) :
    Shear.Error 1 (slope S M i j) := by
  obtain ⟨e,he,hh⟩ := small_raw hv hd hD hm i j
  have ht := raw_tame hv hd hD hm i j
  have hc := Shear.Poly.bdd (Band.cutoff (frame hm.1))
  apply Shear.local_error
  · refine ⟨_,((cutoff_poly (frame hm.1)).mul he).add (hc.mul
      (ht.rate.add ((Shear.Poly.const (order i+order j)).mul he))),?_⟩
    filter_upwards [hh,ht.diff,Band.tend.eventually (OpTime.neighborhood hm.1),
      Band.tend.eventually (Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1)))]
      with q hq ht' hr hl
    rw [identity hm.1 hm.2.1 hs hr hl ht',hq,pow_one,obs]
    ring
  filter_upwards [OpTime.neighborhood hm.1] with h hr p hp
  exact off hr hp S i j


end Corner.FormSpeed
