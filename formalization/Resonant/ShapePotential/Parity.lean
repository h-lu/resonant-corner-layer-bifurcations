module
public import Resonant.ShapePotential.Remainder

@[expose] public noncomputable section
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

lemma zeroth (B : Block v P) (q p : Plane) :
    term B 0 q p = v.lower (ShapeAngle.radius P q.1 p.2*p.1 / ShapeAngle.radius P q.1 p.2) /
      (ShapeAngle.radius P q.1 p.2)^2 := by
  rw [term,B.profiles.zero]
  exact ShapeODE.leading_value v P ..

lemma even (B : Block v P) (q p : Plane) :
    term B 0 q (ShapeOrder.flip p) = term B 0 q p := by
  rw [zeroth,zeroth]
  simp only [ShapeOrder.flip,mul_neg,neg_div,B.cal.lower.even _]

lemma center (B : Block v P) (hq : q.1 ∈ P.I) (p : Plane) :
    slide (ShapeKinetic.radius P ^ 2) q p * term B 0 q p = v.lower p.1 := by
  have ha := ShapeAngle.positive_radius B.family hq p.2
  rw [zeroth,mul_div_cancel_left₀ _ ha.ne']
  exact mul_div_cancel₀ _ (pow_pos ha 2).ne'

lemma odd_first (hr : ρ ∈ B.K) (x : ℝ) :
    Function.Odd (fun z => (B.Y ρ).first z x) := by
  obtain ⟨y,W,_,_,_,_,_,_,hj,hw,hg,_⟩ := B.sum Subset.rfl B.compact
  have hd : TorusJet.ShapeReg W ρ := fun j s t => (hw j ρ hr s).2 t
  obtain ⟨C,hC,hu⟩ := hg 1 0
  refine TorusJet.first_odd B.cal B.family (B.inside hr) (B.smooth (B.inside hr))
    hd (hj ρ hr).2.1 x ⟨C,hC,2,?_⟩
  intro s
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,TorusJet.slice,one_add_one_eq_two] using
    hu ρ hr s x

lemma first (hk : K ⊆ interior B.K) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (step * term B 1) := by
  apply ShapeOrder.Pure.exact_odd ((rated_step K false).mul (rated_term B D₀ 1))
  filter_upwards [inside K] with y hy
  filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp (hk hy.1))] with q hq
  change q.2 * (B.Y q.1).first y.2.1 y.2.2 +
    1 * (q.2 * (B.Y q.1).first (-y.2.1) y.2.2) = 0
  have he := odd_first hq y.2.2 y.2.1
  dsimp only at he
  rw [he,one_mul,mul_neg,add_neg_cancel]

lemma sum_pure (hk : K ⊆ interior B.K) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (total B) := by
  have he := ShapeOrder.Pure.high (beyond (hk.trans interior_subset) D₀) 1
  simpa only [sub_add_cancel] using he.add (first hk D₀)

end Corner.ShapePotential
