module
public import Resonant.GraphBounds.Decompose

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}


def Coefficients (R : Regime ι) (S : Scale) (M : Cylinder) :=
  ∀ I J, Symbol R (fun i => Strip.correction S M (R.h i) I J)

lemma Coefficients.regular (he : Coefficients R S M) (ha : Cost R false B) :
    Regular R S (fun i => basic S M (R.h i) (B i)) := by
  have ht := (Cost.h R).mul (Cost.const R M.ρ)
  have hu : Cost R false (fun i => (((R.h i*M.ρ)^2:ℝ):ℂ)) := by
    simp only [sq]
    exact (ht.mul ht).clm Complex.ofRealCLM
  have hh := (Symbol.one R).regular S
  exact (((hh 1 1).add ((hh 2 2).mul hu)).sub
    ((regular_bracket R S).mul (ha.clm Complex.ofRealCLM))).add
      (Regular.sum Finset.univ fun i _ => Regular.sum Finset.univ fun j _ => (he i j).regular S i j)

lemma Coefficients.eqn (he : Coefficients R S M) (hv : Calibrated v)
    (ha : Cost R false B)
    (hh : ∀ᶠ i in R.l, Doublet.BandAt v M S L c C (R.h i))
    (hy : ∀ᶠ i in R.l, CMode v M (R.h i) 0 (B i) (Y i)) :
    Equation R S (fun i => discrepancy v M (R.h i) (B i)) Y := by
  refine ⟨hy.mono fun i hi => hi.1,hy.mono (fun i hi g hg => sub_eq_zero.mpr (hi.2.2 g hg)),?_⟩
  intro d
  refine (((he.regular ha).step d).add ((wall_regular R S d).mul (Cost.const R (2:ℂ)))).congr ?_
  filter_upwards [hh] with i hi g f hg hf
  simp only [Words.comm,decompose hv hi.valid hi.scale (gen_rapid d hg) hf,
    decompose hv hi.valid hi.scale hg (gen_rapid d hf)]
  ring

theorem eigen (he : Coefficients R S M) (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : 0 ≤ b) (ha : ∀ᶠ i in R.l, |B i| ≤ b)
    (hh : ∀ᶠ i in R.l, Doublet.BandAt v M S L c C (R.h i))
    (hy : ∀ᶠ i in R.l, CMode v M (R.h i) 0 (B i) (Y i)) (s : List Letter) :
    Growth R (fun i => waveNorm (run s (Y i))) := by
  have hc : Cost R false B :=
    Cost.of_le (Rate.const R hb) (ha.mono fun i hi => by simpa only [Real.norm_eq_abs] using hi)
  have h := he.eqn hv hc hh hy
  exact (h.all (estimate hm hb hh ha) (hy.mono fun i hi => Trial.normal hi) s).wave
    (h.rapid.mono fun i hi => rapid s hi)


end Corner.GraphBounds
