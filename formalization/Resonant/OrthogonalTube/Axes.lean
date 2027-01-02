module
public import Resonant.OrthogonalTube.Trace

@[expose] public noncomputable section
namespace Corner.OrthogonalTube
open Set Filter Topology MeasureTheory JetPull
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N n : ℕ} {x y z v w u : E N} {f : Field N} {M : Cylinder}
  {a b c h r t φ s g J : ℝ} {τ : Bool} {p q d e : Slot} {X : Slot → E N} 
  {A B C : Slot → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Slot → Y}


lemma rad (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun r => F (r,p.2)) (D R F p) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))

lemma tan (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun t => F (p.1,t,p.2.2)) (D T F p) p.2.1 :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))

lemma ang (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun t => F (p.1,p.2.1,t)) (D P F p) p.2.2 :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const p.2.2 p.1).prodMk
    ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id' p.2.2)))

lemma independent {a : ℝ → ℝ → Y} (h : DifferentiableAt ℝ (fun q : Slot => a q.1 q.2.1) p) :
    D P (fun q => a q.1 q.2.1) p = 0 :=
  (ang h).unique (hasDerivAt_const p.2.2 (a p.1 p.2.1))

def cast (A : Slot → ℝ) : CylinderOp.Space := fun p => (A p : ℂ)

open CylinderOp

lemma dRad (ha : ContDiffAt ℝ ∞ A p) (hc : DifferentiableAt ℝ C p) :
    deriv (fun t => (C (t,p.2):ℂ) * dz (slice (cast A) p.2.2) t p.2.1) p.1 =
      ↑(D R (fun q => C q * D R A q) p) := by
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he := (rad (F := fun q => C q * D R A q)
    (hc.mul ((D_smooth ha R).differentiableAt (by simp)))).ofReal_comp
  refine (HasDerivAt.congr_of_eventuallyEq he ?_).deriv
  filter_upwards [ht.eventually (D_near ha)] with t hh
  rw [Complex.ofReal_mul]
  exact congrArg ((C (t,p.2):ℂ) * ·) (rad hh).ofReal_comp.deriv

lemma dTan (ha : ContDiffAt ℝ ∞ A p) (hc : DifferentiableAt ℝ C p) :
    deriv (fun t => (C (p.1,t,p.2.2):ℂ) * dx (slice (cast A) p.2.2) p.1 t) p.2.1 =
      ↑(D T (fun q => C q * D T A q) p) := by
  have ht : Tendsto (fun t => (p.1,t,p.2.2)) (𝓝 p.2.1) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he := (tan (F := fun q => C q * D T A q)
    (hc.mul ((D_smooth ha T).differentiableAt (by simp)))).ofReal_comp
  refine (HasDerivAt.congr_of_eventuallyEq he ?_).deriv
  filter_upwards [ht.eventually (D_near ha)] with t hh
  rw [Complex.ofReal_mul]
  exact congrArg ((C (p.1,t,p.2.2):ℂ) * ·) (tan hh).ofReal_comp.deriv

lemma dAng (ha : ContDiffAt ℝ ∞ A p) : angle (cast A) p = ↑(D P (D P A) p) := by
  have ht : Tendsto (fun t => (p.1,p.2.1,t)) (𝓝 p.2.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have he := (ang ((D_smooth ha P).differentiableAt (by simp))).ofReal_comp
  unfold angle
  refine (HasDerivAt.congr_of_eventuallyEq he ?_).deriv
  filter_upwards [ht.eventually (D_near ha)] with t hh
  exact (ang hh).ofReal_comp.deriv


end Corner.OrthogonalTube
