module
public import Resonant.FibreGauge.Extend
public import Resonant.Strip.Multiplier
public import Resonant.Band.Values

@[expose] public noncomputable section
namespace Corner.FibreMultiplier
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
open FibreGauge (Warp)
-- The coefficient is local to the compact range of heights.
set_option linter.concreteInstances false
variable [warp : Warp] {f : Wave} {M : Cylinder} {h z r x : ℝ} {p : Strip.Plane}

def altitude (M : Cylinder) (r x : ℝ) := M.γ x 1 + r * M.n x 1

def coeff (M : Cylinder) (r x : ℝ) := Warp.g (altitude M r x)

def leading (M : Cylinder) (x : ℝ) := coeff M 0 x * Nzero M x

def value (M : Cylinder) (h z x : ℝ) :=
  let r := h*M.a x*z
  let t := switch M h z
  (1-t)*leading M x + t*coeff M r x*((M.b r x)^2 / M.U r x)

def base (M : Cylinder) (p : Strip.Plane) := coeff M (p.1*M.a p.2) p.2

lemma pos (M : Cylinder) (r x : ℝ) : 0 < coeff M r x := Warp.pos _

variable (H : Strip.Frame M)
include H

lemma smooth : ContDiff ℝ ∞ (Function.uncurry (coeff M)) := by
  have he : ContDiff ℝ ∞ (fun x : ℝ => M.γ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff.comp H.ga
  have hn : ContDiff ℝ ∞ (fun x : ℝ => M.n x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff.comp H.ns
  exact Warp.smooth.comp ((he.comp contDiff_snd).add (contDiff_fst.mul (hn.comp contDiff_snd)))

lemma periodic (r : ℝ) : Function.Periodic (coeff M r) period := by
  intro x
  simp only [coeff,altitude,H.gp x,H.np x]

lemma base_smooth : ContDiff ℝ ∞ (base M) :=
  (smooth H).comp ((contDiff_fst.mul (H.sm.comp contDiff_snd)).prodMk contDiff_snd)

lemma base_per : Strip.Periodic (base M) := by
  intro z x
  simp only [base,H.per x,periodic H _ x]

lemma inside (h : ℝ) : Strip.Inside h (fun p => coeff M (Strip.radius M h p) p.2) := by
  constructor
  · intro p _
    exact ((smooth H).comp (((contDiff_const.mul (H.sm.comp contDiff_snd)).mul
      contDiff_fst).prodMk contDiff_snd)).contDiffAt
  intro z _ x
  simp only [Strip.radius,H.per x,periodic H _ x]

end Corner.FibreMultiplier
