module
public import Resonant.PulseArc.Windows

@[expose] public noncomputable section
namespace Corner.PulseRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}

def relative (B : Base N) (f : ι → RealPath N) (z : ι × ℝ) :=
  massD B ((f z.1).graph 0) 0 / massD B ((f z.1).graph 0) z.2

lemma mass (s : Source B R L A₀ T p f) :
    Cost (narrow R) true (fun z => relative B f z - 1) := by
  refine (cost_div (neg_cost (changed (s.moment 1)))
    (narrow_cost (s.inv_mass 0).base.val)).congr ?_
  filter_upwards [(shrink R p).eventually s.mass_pos] with z hz
  change massD B ((f z.1).graph 0) 0 / massD B ((f z.1).graph 0) z.2 - 1 =
    -(massD B ((f z.1).graph 0) z.2 - massD B ((f z.1).graph 0) 0) /
      massD B ((f z.1).graph 0) z.2
  change 0 < massD B ((f z.1).graph 0) z.2 at hz
  field_simp
  ring

def Accurate (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N)
    (H δ t ε : ℝ) :=
  ∀ y : ℝ, y^2 = -(ScalarModel.form (X B)).value (parD B d U χ H δ t) →
    ScalarModel.Accurate (emb B) δ (massD B χ 0 / massD B χ t) ε (parD B d U χ H δ t,y)

lemma accuracy (s : Source B R L A₀ T p f) (b : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ P in atTop, ∀ᶠ i in R.l, ∀ t ∈ times R P i,
      Accurate B ((f i).data 0) ((f i).ref 0) ((f i).graph 0) (R.h i) (R.h i^K) t (R.h i^b) := by
  have hp : ∀ᶠ i in (powers (narrow R)).l, 0 < epsilon (narrow R) i :=
    (powers (narrow R)).pos.mono fun i hi => Real.rpow_pos_of_pos hi i.1
  let Z := fun z : ℝ × ι × ℝ => pars B R f z.1 z.2.1 0 z.2.2
  have hs : Cost (powers (narrow R)) true Z := s.controls.params_flat
  have ha := ScalarModel.root_accuracy (S := powers (narrow R)) (p := Z) (d := epsilon (narrow R))
    (emb B) hs hp (epsilon_flat (narrow R))
    (k := fun i => relative B f i.2) (base_cost (mass s)) b
  filter_upwards [powers_iff.mp ha] with K hK
  filter_upwards [opens hK] with P hP
  exact (over_iff.mp hP).mono fun _ hi t ht => (hi _ ht).2


end Corner.PulseRoot
