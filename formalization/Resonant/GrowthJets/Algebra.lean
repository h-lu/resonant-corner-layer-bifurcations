module
public import Resonant.GrowthJets.Space

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

namespace Tower
lemma add (h : Tower R b₀ B Y k) (g : Tower R b₀ B W k) : Tower R b₀ B (Y+W) k := by
  refine ⟨(h.reg.and g.reg).mono fun _ hi _ hx => (hi.1 _ hx).add (hi.2 _ hx),fun j hj => ?_⟩
  refine ((h.bound j hj).add (g.bound j hj)).congr (over_iff.mpr ?_)
  filter_upwards [h.reg,g.reg] with i hi he x hx
  exact iteratedFDeriv_add_apply ((hi _ hx).of_le (by simp)) ((he _ hx).of_le (by simp))

lemma sub (h : Tower R b₀ B Y k) (g : Tower R b₀ B W k) : Tower R b₀ B (Y-W) k := by
  refine ⟨(h.reg.and g.reg).mono fun _ hi _ hx => (hi.1 _ hx).sub (hi.2 _ hx),fun j hj => ?_⟩
  refine ((h.bound j hj).sub (g.bound j hj)).congr (over_iff.mpr ?_)
  filter_upwards [h.reg,g.reg] with i hi he x hx
  exact iteratedFDeriv_sub_apply ((hi _ hx).of_le (by simp)) ((he _ hx).of_le (by simp))

lemma smul (h : Tower R b₀ B Y k) (ha : Cost R false α) :
    Tower R b₀ B (fun i => α i • Y i) k := by
  refine ⟨h.reg.mono fun _ hi _ hx => contDiffAt_const.smul (hi _ hx),fun j hj => ?_⟩
  refine ((h.bound j hj).smul (extend ha (closed B))).congr (over_iff.mpr ?_)
  filter_upwards [h.reg] with i hi x hx
  exact iteratedFDeriv_const_smul_apply ((hi _ hx).of_le (by simp))

lemma scalar (B : ι → Base N) (ha : Cost R b₀ α) (k : ℕ) :
    Tower R b₀ B (fun i _ => α i) k := by
  refine ⟨Eventually.of_forall fun _ _ _ => contDiffAt_const,?_⟩
  intro j _
  by_cases hj : j = 0
  · subst j
    exact zero_iff.mpr (extend ha _)
  simp only [Derivative,iteratedFDeriv_const_of_ne hj,Pi.zero_apply]
  exact Cost.zero ..

lemma mul (h : Tower R b₀ B Y k) (g : Tower R false B W k) : Tower R b₀ B (Y*W) k := by
  have hr : ∀ᶠ i in R.l, Smooth (B i).d.closed ((Y*W) i) :=
    (h.reg.and g.reg).mono fun _ hi _ hx => (hi.1 _ hx).mul (hi.2 _ hx)
  induction k generalizing Y W with
  | zero => exact of_value hr (h.value.mul g.value)
  | succ k ih =>
    refine assemble hr (h.value.mul g.value) fun j => ?_
    have h₁ := ih (h.diff j) g.down ((h.reg.and g.reg).mono fun _ hi _ hx =>
      (dir_smooth hi.1 j _ hx).mul (hi.2 _ hx))
    have h₂ := ih h.down (g.diff j) ((h.reg.and g.reg).mono fun _ hi _ hx =>
      (hi.1 _ hx).mul (dir_smooth hi.2 j _ hx))
    refine (h₁.add h₂).same (hr.mono fun _ hi => dir_smooth hi j) ?_
    filter_upwards [h.reg,g.reg] with i hi he x hx
    exact mul_dir ((hi _ (subset_closure hx)).differentiableAt (by simp))
      ((he _ (subset_closure hx)).differentiableAt (by simp)) j

lemma square (h : Tower R false B Y k) : Tower R false B (Y*Y) k := h.mul h

end Tower

end Corner.GrowthJets
