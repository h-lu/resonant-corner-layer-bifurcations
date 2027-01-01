module
public import Resonant.Folds.Representative
public import Resonant.Folds.Jets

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


namespace Arc
variable {W : Family N} {δ : ℝ}

lemma unique (hg : Smooth B.d.closed g) (c : Arc (restricted B hg) (h^3) u v)
    (hp : reg (restricted B hg) (h^3,u,v))
    (hf : ClassicalField B.d f) (hu : ∀ x : B.d.closed, f x = u x)
    (hδ : 0 < δ)
    (hrep : ∀ t, |t| < δ → (∀ x : B.d.closed, W t x = c.state t x) ∧
      c.param t ^ 3 = c.lam t ∧ pair B v (c.state t - u) = t) :
    ∃ ε > 0, ∀ b F, Solves (B.d.perturb g) b F → |b-h| < ε → Close B.d 2 ε F f →
      ∃! t, |t| < δ ∧ c.param t = b ∧ Same B.d (W t) F := by
  obtain ⟨ε,hε,h⟩ := c.pullback hp hδ
  refine ⟨ε,hε,fun b F hF hb hc => ?_⟩
  let w := res B (classical_cont (sol_classical hF))
  have hw : ∀ x : B.d.closed, F x = w x := fun _ => rfl
  have eu : u = res B (classical_cont hf) := ContinuousMap.ext (fun x => (hu x).symm)
  have hd : dist w u < ε := by
    rw [eu]
    exact close_dist hε _ _ hc
  let t := pair B v (w-u)
  obtain ⟨ht,hb',hw'⟩ := h b w hb hd (to_eqn hg hF hw)
  obtain ⟨hr,hc',_⟩ := hrep t ht
  refine ⟨t,⟨ht,?_,?_⟩,?_⟩
  · exact (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.injective (hc'.trans hb')
  · change c.state t = w at hw'
    intro x hx
    have hh := hr ⟨x,hx⟩
    rw [hw'] at hh
    exact hh.trans (hw ⟨x,hx⟩).symm
  · rintro s ⟨hs,_,he⟩
    obtain ⟨h1,_,h2⟩ := hrep s hs
    have hh : c.state s = w := ContinuousMap.ext fun x =>
      (h1 x).symm.trans ((he x.2).trans (hw x))
    rw [← h2,hh]

end Arc


end Corner.Folds

