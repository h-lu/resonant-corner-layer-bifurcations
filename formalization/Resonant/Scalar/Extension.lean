module
public import Resonant.Scalar.Response
public import Resonant.Germ.FactorAt

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


def series (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    Expansion (level (A := A)) := expansionOf level_reg.analyticAt

def scale (p : Param A) := (series A).scale (form A).value p
def scaleFactor (p : Param A) := (series A).factor (form A).value p
def ratio (z : Arg A) := (series A).ratio z

lemma scale_reg : ContDiffAt ℝ ω (scale (A := A)) 0 :=
  (series A).scale_reg level_axis ((form A).reg f_reg) ((form A).zero f_axis)

lemma scale_one : scale (0:Param A) = 1 :=
  (series A).scale_one level_axis ((form A).zero f_axis)

lemma ratio_reg : ContDiffAt ℝ ω (ratio (A := A)) 0 := (series A).ratio_reg
lemma ratio_two : ratio (0:Arg A) = 2 := ((series A).initial level_axis).1

structure Center (p : Param A) : Prop where
  zero : (series A).level p 0 = 0
  factor : 0 < scaleFactor p
  value : ContDiffAt ℝ ω (form A).value p
  reg : ContDiffAt ℝ ω scale p

lemma center : ∀ᶠ p in 𝓝 (0:Param A), Center p := by
  have ht : Tendsto (fun p : Param A => (p,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (series A).level_real,level_zero,
    (series A).factor_pos level_axis ((form A).reg f_reg) ((form A).zero f_axis),
    ((form A).reg f_reg).eventually (by simp),scale_reg.eventually (by simp)] with p he hz hp hv hs
  exact ⟨by simpa only [hz,Complex.ofReal_zero] using he,hp,hv,hs⟩

structure RealAt (z : Arg A) : Prop where
  agrees : (series A).level z.1 z.2 = (level z : ℂ)
  split : level z = z.2 * ratio z
  positive : 0 < ratio z
  valid : Valid (translate z)
  right : (form A).Y (translate z) = z.2
  inv : ContDiffAt ℝ ω (form A).X z

lemma realAt : ∀ᶠ z in 𝓝 (0:Arg A), RealAt z := by
  have ht : Tendsto (translate (A := A)) (𝓝 0) (𝓝 0) := by
    simpa only [translate_zero] using (translate_reg (A := A)).continuousAt.tendsto
  filter_upwards [(series A).level_real,(series A).relative level_axis level_zero,
    ht.eventually valid,(form A).inv.right,(form A).inv.analytic.eventually (by simp)]
      with z he hr hv hh h
  exact ⟨he,hr.1,hr.2,hv,hh,h⟩

lemma complexAt : ∀ᶠ z in 𝓝 (0:Param A × ℂ),
    ContDiffAt ℝ ω (Function.uncurry (series A).level) z :=
  ((series A).regularLevel.contDiffAt (n := ω)).eventually (by simp)

end Corner.ScalarModel
