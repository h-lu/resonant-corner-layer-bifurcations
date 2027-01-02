module
public import Resonant.Smooth.Coordinates

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
open Corner Folds Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 360000
variable {N n : ℕ} {P : Base N} {x a e : E N}
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {I : Opens Y} {t : Y} {u v : Y → X P} {L : A →L[ℝ] X P}


open Definer
namespace FacePanel
variable {d : Data N} {q : Field N} (h : Definer d a e q)
def zeroTime (z : Y × E N) : ℝ × E N := (0,z.2)

def side (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : Definer d a e q) :
    Face (Y × E N) where
  L := -(fderiv ℝ q a).comp (ContinuousLinearMap.snd ℝ Y (E N))
  axis := (0,e)
  one := h.flat.one

def fwd (z : Y × E N) := (z.1,(h.fromPlane (zeroTime z)).2)
def rev (z : Y × E N) := (z.1,(h.toPlane (zeroTime z)).2)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma right (z : Y × E N) : fwd h (rev h z) = z :=
  Prod.ext rfl (congrArg (Prod.snd : ℝ × E N → E N) (h.right (zeroTime z)))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma at_base (t : Y) : rev h (t,a) = (t,(0:E N)) :=
  Prod.ext rfl (congrArg (Prod.snd : ℝ × E N → E N) (h.to_center 0))

lemma time_c (z : Y × E N) : ContDiffAt ℝ ∞ zeroTime z :=
  contDiffAt_const.prodMk contDiffAt_snd

lemma from_c (hd : Geometry d) (t : Y) :
    ∀ᶠ z in 𝓝 (t,(0:E N)), ContDiffAt ℝ ∞ (fwd h) z :=
  (((time_c (t,(0:E N))).continuousAt.tendsto).eventually (h.from_c hd 0)).mono
    fun z hz => contDiffAt_fst.prodMk (hz.comp z (time_c z)).snd

lemma to_c (hd : Geometry d) (t : Y) :
    ∀ᶠ z in 𝓝 (t,a), ContDiffAt ℝ ∞ (rev h) z :=
  (((time_c (t,a)).continuousAt.tendsto).eventually (h.to_c hd 0)).mono
    fun z hz => contDiffAt_fst.prodMk (hz.comp z (time_c z)).snd

lemma into (hd : Geometry d) (t : Y) :
    ∀ᶠ z in 𝓝 (t,(0:E N)), z ∈ (side Y h).pos → (fwd h z).2 ∈ d.Ω :=
  ((time_c (t,(0:E N))).continuousAt.tendsto).eventually (h.into hd 0)

lemma out (hd : Geometry d) (t : Y) :
    ∀ᶠ z in 𝓝 (t,a), z.2 ∈ d.closed → rev h z ∈ (side Y h).above :=
  ((time_c (t,a)).continuousAt.tendsto).eventually (h.out hd 0)

end FacePanel

end Corner.Up
