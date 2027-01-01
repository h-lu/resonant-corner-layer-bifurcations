module
public import Resonant.FibreCurve.Envelope
public import Resonant.FormSpeed.Raw
public import Resonant.FormSpeed.Identity
public import Resonant.FormSpeed.Mode
public import Resonant.FormSpeed.Laws
public import Resonant.TubeJets.Matrix

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.FormSpeed.Raw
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

lemma axial_raw_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (i j : Axis) : Tame (raw v M i j) := by
  have H := frame hm.1
  have hn := ((normal_tame H i).mul (normal_tame H j)).sub
    (Tame.const (Strip.normal i * Strip.normal j))
  have ha := (((slide_tame (xx_smooth H)).mul (row_tame H i)).mul (row_tame H j)).sub
    (Tame.const (M.ρ^2*tangent i*tangent j))
  have hv' := ((axial_difference_tame hv hd hD hm).mul (Tame.const (val i))).mul (Tame.const (val j))
  exact (hn.add ha).add hv'

lemma axial_small_raw (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (i j : Axis) :
    ∃ e, Shear.Poly e ∧ ∀ᶠ q in Band.limit, raw v M i j q.h q.p = q.h * e q := by
  obtain ⟨hw,e,he,h⟩ := axial_matrix_lin hv hd hD hm i j
  refine ⟨_,hw.add (Shear.Poly.time.mul he),?_⟩
  filter_upwards [h] with q hq
  rw [raw_eq (frame hm.1) hm.2.1,hq]
  ring
end Corner.FormSpeed

-- Fibre-weighted version of Resonant.FormSpeed.Identity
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

theorem axial_bounds (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (hs : S.L.potential = v.lower) (i j : Axis) :
    Shear.Error 1 (slope S M i j) := by
  obtain ⟨e,he,hh⟩ := axial_small_raw hv hd hD hm i j
  have ht := axial_raw_tame hv hd hD hm i j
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

-- Fibre-weighted version of Resonant.FormSpeed.Mode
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

lemma axial_fixed (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (hs : S.L.potential = v.lower)
    (L : Levels) (c C : ℝ) (hp : 0 < c) :
    ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), BandAt v M S L c C h → FormBound v M L c A h := by
  obtain ⟨d,hδ,ha⟩ := axial_comparison hv hd hD hm hs L c C hp
  have hb := Envelope.beta hv hm.1 (Envelope.axial_first_symbol hv hd hD hm)
  obtain ⟨B,hB,ht⟩ := sum_bound hv hm.1 hb (axial_bounds hv hd hD hm hs) hδ
  obtain ⟨A,hA,hk⟩ := Doublet.kinetic hv hm.1 hb hδ S
  have hp' := Meridian.positive
  refine ⟨(2*A+B)/period,by positivity,?_⟩
  filter_upwards [ha,ht,OpTime.neighborhood hm.1] with h he h₀ hr H n m hn σ f hf
  have hx : m = 0 := hn.1.resolve_left (by simp [hm.2.1])
  subst m
  let p := H.point hn
  obtain ⟨X,hX⟩ := he H n hn σ f hf
  let Y := Meridian.lift S hf.1
  have h₁ : |total M h Y| ≤ B*h := h₀ p rfl Y X hX
  have h₂ : |(h*M.ρ)^2 * ‖Meridian.X S.A Y‖^2 - (meridianK M h n)^2 * Rayleigh.mass Y|
      ≤ A*h := hk p Y X hX
  have hm' : Rayleigh.mass Y = period := by
    rw [Rayleigh.mass,show ‖J S.A Y‖ = Real.sqrt period from
      (read (Meridian.mem hf.1)).normal_iff.mp hf.2.1,Real.sq_sqrt hp'.le]
  rw [hm'] at h₂
  simp only [Nat.cast_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,hm.2.1,Bool.false_eq_true,ite_false]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp',mul_comm _ period,← abs_of_pos hp',← abs_mul]
  rw [mul_sub,log_formula hs hr hf.1,abs_le]
  unfold Y at h₁ h₂
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]
end Corner.FormSpeed

-- Fibre-weighted version of Resonant.FormSpeed.Laws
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

lemma axial_common (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (hl : Enumerates v M L) (hs : S.L.potential = v.lower) :
    ∃ c > 0, ∃ C > 0, ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      BandAt v M S L c C h ∧ FormBound v M L c A h := by
  obtain ⟨c,hc,C,hC,h⟩ := axial_bands hv hd hD hm hl hs
  obtain ⟨A,hA,h₁⟩ := axial_fixed hv hd hD hm hs L c C hc
  exact ⟨c,hc,C,hC,A,hA,(h.and h₁).mono fun _ h => ⟨h.1,h.2 h.1⟩⟩
end Corner.FormSpeed

-- Fibre-weighted version of Resonant.TubeJets.Matrix
namespace Corner.TubeJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {P Q : Strip.Field} {p q : Plane}
  {ι : Type} {R : Regime ι} {u : ι → Plane} {F G : ι → Strip.Field} {I J : Axis}
  {h z x a b : ℝ} {n k : ℕ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U : Family 2}
variable {N : ℕ} {d : Data N} {D T : Set (Corner.E N)} {V : Family N}
  {g : JetPull.Angles → Corner.E N} {w : ι → JetPull.Slot}

theorem axial_plane_coefficients (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (R : Regime ι) (S : Scale) :
    GraphBounds.Coefficients R S M :=
  coefficients hm.1 (axial_plane hv hd hD hm R) S
end Corner.TubeJets
