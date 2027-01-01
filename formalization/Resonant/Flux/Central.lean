module
public import Resonant.Flux.Potential

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


def flatWave (v : Normal) (M : Cylinder) (h a : ℝ) (u : Wave) : Wave :=
  fun z x => ((2*v.lower z:ℝ):ℂ)*u z x - dz (dz u) z x -
    (((h*M.ρ)^2:ℝ):ℂ) * dx (dx u) z x - (a:ℂ)*u z x

def flatVector (v : Normal) (M : Cylinder) (h a : ℝ) (u : Wave) : H :=
  rep (potWave v u) - rep (dz (dz u)) - (((h*M.ρ)^2:ℝ):ℂ) • rep (dx (dx u)) - (a:ℂ) • rep u

lemma flat_rep (hv : Calibrated v) (hu : rapidWave u) (M : Cylinder) (h a : ℝ) :
    Rep (flatVector v M h a u) (flatWave v M h a u) :=
  (((read (pot_mem hv hu)).sub (read (Meridian.mem (dz_rapid (dz_rapid hu))))).sub
    ((read (Meridian.mem (dx_rapid (dx_rapid hu)))).smul _)).sub
      ((read (Meridian.mem hu)).smul _)

lemma flat_pair (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) (M : Cylinder) (h a : ℝ) (s : graph S.A) :
    ⟪s,central S M h (Meridian.lift S hu)⟫_ℂ - (a:ℂ)*⟪J S.A s,rep u⟫_ℂ =
      ⟪J S.A s,flatVector v M h a u⟫_ℂ := by
  have hz : Meridian.Z S.A (Meridian.lift S hu) = rep (dz u) := (lifted S hu).z.val
  have hx : X S.A (Meridian.lift S hu) = rep (dx u) := (lifted S hu).x.val
  simp only [central,add_apply,smul_apply,inner_add_right,inner_scale_right,square_pair,
    hz,hx,(parts s (dz_rapid hu)).1,(parts s (dx_rapid hu)).2,potential_pair hv hs hu,
    J_lift,flatVector,inner_sub_right,inner_smul_right]
  push_cast
  ring

lemma defect_pair (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) (M : Cylinder) (h t a : ℝ) (s : graph S.A) :
    ⟪s,Duo.defect (Rungs.family S M h t 0) a (Meridian.lift S hu)⟫_ℂ =
      ⟪J S.A s,flatVector v M h a u⟫_ℂ + (t:ℂ)*⟪s,patch S M h (Meridian.lift S hu)⟫_ℂ := by
  rw [Duo.defect,plus_pair,Rungs.family,plus_pair,J_lift,add_apply,
    inner_add_right,smul_apply,inner_scale_right,← flat_pair hv hs hu]
  push_cast
  ring


end Corner.Flux
