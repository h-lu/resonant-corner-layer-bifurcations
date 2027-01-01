module
public import Resonant.Folds.Scale

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


lemma derivative_congr {d : Data N} (ho : IsOpen d.Ω) (hs : Same d f g)
    (hf : ∀ x ∈ d.closed, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ d.closed, ContDiffAt ℝ 1 g x) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) d.closed := by
  have h : EqOn f g d.Ω := EqOn.mono subset_closure hs
  have he : EqOn (fderiv ℝ f) (fderiv ℝ g) d.Ω :=
    fun x hx => (h.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq
  exact he.of_subset_closure
    (fun x hx => ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    (fun x hx => ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    subset_closure Subset.rfl

lemma solves_congr {d : Data N} (ho : IsOpen d.Ω) (hs : Solves d h f) (he : Same d f g)
    (hg : ∀ x ∈ d.closed, ContDiffAt ℝ 2 g x) : Solves d h g := by
  refine ⟨hs.1,⟨hg,fun x hx ν hν => ?_⟩,fun x hx => ?_⟩
  · have h := derivative_congr ho he (fun x hx => (hs.2.1.1 x hx).of_le (by decide))
      (fun x hx => (hg x hx).of_le (by decide))
    rw [← h (frontier_subset_closure hx)]
    exact hs.2.1.2 _ hx _ hν
  · have h : EqOn f g d.Ω := EqOn.mono subset_closure he
    have e := h.eventuallyEq_of_mem (ho.mem_nhds hx)
    rw [F,← UC.lap_congr e,← e.eq_of_nhds]
    exact hs.2.2 x hx

lemma solution_of_eqn (hg : Smooth B.d.closed g) (hh : 0 < h)
    (he : eqn (h^3) u (restricted B hg) = 0)
    (hu : ∀ x : B.d.closed, f x = u x)
    (hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ 2 f x) :
    Solves (B.d.perturb g) h f := by
  obtain ⟨F,hs,hF⟩ := to_solution hh hg he
  exact solves_congr B.ok.isOpen hs (fun x hx => (hF ⟨x,hx⟩).trans (hu ⟨x,hx⟩).symm) hf

namespace Arc
variable (c : Arc z a u v) {W : Family N}

def Rep (W : Family N) :=
  ∀ᶠ t in 𝓝 0, ∀ x : B.d.closed, W t x = c.state t x

lemma deriv_at (hp : reg z (a,u,v)) (hr : c.Rep W) (hφ : ∀ x : B.d.closed, φ x = v x) :
    ∀ x ∈ B.d.closed, deriv (fun t => W t x) 0 = φ x := by
  intro x hx
  let y : B.d.closed := ⟨x,hx⟩
  have hd := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt _ (c.deriv_state hp)
  have h : HasDerivAt (fun t => W t x) (v y) 0 :=
    hd.congr_of_eventuallyEq (hr.mono fun _ hy => hy y)
  exact h.deriv.trans (hφ y).symm

lemma rep_proj (hr : c.Rep W) (hu : ∀ x : B.d.closed, f x = u x)
    (hφ : ∀ x : B.d.closed, φ x = v x) :
    ∀ᶠ t in 𝓝 0, Pairing B.d φ (W t - f) = t := by
  filter_upwards [hr,c.proj] with t hw he
  have h : ∀ x : B.d.closed, (W t - f) x = (c.state t-u) x := by
    intro x
    simp only [Pi.sub_apply,hw,hu,ContinuousMap.sub_apply]
  exact (pair_rep hφ h).symm.trans he

lemma as_solution (hg : Smooth B.d.closed g) (d : Arc (restricted B hg) a u v)
    (hr : d.Rep W)
    (hd : ∀ᶠ t in 𝓝 0, ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) :
    ∀ᶠ t in 𝓝 0, Solves (B.d.perturb g) (d.param t) (W t) := by
  filter_upwards [hr,hd,d.param_pos,d.cube_param,d.sol] with t hw hD hpos he hs
  refine solution_of_eqn hg hpos (u := d.state t) (by rw [he]; exact hs) hw ?_
  intro x hx
  have hc : ContDiffAt ℝ ∞ (fun y : E N => (t,y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact ((hD x hx).comp x hc).of_le (by simp)

end Arc


end Corner.Folds

